import Lean

/- Diagnostic only. Run from the project root after compiling Audit.lean.
   This file is outside the proof imports. Count inductive families once.
   Constructors and recursors are checked with their inductive declarations. -/

open Lean

def units (ci : ConstantInfo) : Nat :=
  if ci.isUnsafe || ci.isPartial then 0 else
  match ci with
  | .ctorInfo _ | .recInfo _ => 0
  | .inductInfo i => if i.all.head? == some i.name then 1 else 0
  | .quotInfo q => if q.name == `Quot then 1 else 0
  | _ => 1

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Audit}] {} (trustLevel := 0)
  let mut total := 0
  let mut quotientNames : NameSet := {}
  let mut project := 0
  let mut extras : NameSet := {}
  let mut used : NameSet := {}
  let mut axs := 0
  for (n,ci) in env.constants.map₁.toList do
    if let .quotInfo _ := ci then quotientNames := quotientNames.insert n
    let k := units ci
    total := total + k
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Y64).isPrefixOf mod then
        project := project + k
        if let .axiomInfo _ := ci then axs := axs + 1
        if ci.isUnsafe || ci.isPartial then
          let .str base "_unsafe_rec" := n
            | throw (IO.userError s!"Unexpected excluded name {n}")
          let some original := env.find? base
            | throw (IO.userError s!"Missing definition {base}")
          if original.isUnsafe || original.isPartial || !ci.isPartial || ci.isUnsafe then
            throw (IO.userError s!"Unexpected declaration status for {n}")
          IO.println s!"Generated recursion helper {n} has a total counterpart {base}"
          extras := extras.insert n
        else
          used := used ++ ci.getUsedConstantsAsSet
  unless env.contains `Y64.nonunique && env.contains `Y64.witnesses do
    throw (IO.userError "Missing result declarations")
  for n in extras do
    if used.contains n then
      throw (IO.userError s!"A logical declaration references {n}")
  IO.println s!"Imported modules including Audit: {env.header.moduleNames.size}"
  IO.println s!"Y64 modules: {(env.header.moduleNames.filter (fun m => (`Y64).isPrefixOf m)).size}"
  IO.println s!"Y64 compiler helpers excluded from replay: {extras.toList.length}"
  IO.println "References from Y64 logical declarations to those helpers: 0"
  IO.println s!"Y64 local axiom declarations: {axs}"
  IO.println s!"Y64 replay units: {project}"
  -- Lean4Lean calls addQuot for each of four quotient names. One call
  -- installs all four, and the next three leave that environment unchanged.
  IO.println s!"Full replay units with one quotient declaration: {total}"
  IO.println s!"Quotient names: {quotientNames.toList}"
  IO.println s!"Expected Lean4Lean count: {total + quotientNames.toList.length - 1}"
  unless axs == 0 do
    throw (IO.userError "Unexpected local axioms")
