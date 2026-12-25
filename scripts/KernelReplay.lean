import Lean.Replay

/- Run after lake build with lake env lean --run scripts/KernelReplay.lean.
   This is a diagnostic program. It is outside the proof imports. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{module := `Y64}] {} (trustLevel := 0)
  let mut todo : List Name := []
  for (n, ci) in source.constants.map₁.toList do
    if let some idx := source.getModuleIdxFor? n then
      let m := source.header.moduleNames[idx.toNat]!
      if (`Y64).isPrefixOf m && !ci.isUnsafe && !ci.isPartial then
        todo := n :: todo
  let roots := todo
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n :: more := todo | break
    todo := more
    if selected.contains n then continue
    let some ci := source.find? n
      | throw (IO.userError s!"Unknown constant {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Unexpected runtime dependency {n}")
    selected := selected.insert n ci
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      axs := axs.insert n
    if let .inductInfo i := ci then todo := i.all ++ todo
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  unless roots.contains `Y64.nonunique && roots.contains `Y64.Origin.distance_rule do
    throw (IO.userError "Missing theorem")
  IO.println s!"Local logical constants: {roots.length}"
  IO.println s!"Selected constants including dependencies: {selected.size}"
  IO.println s!"Axiom declarations: {axs.toList}"
  -- The kernel adds Quot, Quot.mk, Quot.ind and Quot.lift in one declaration.
  -- Keep module boundaries as private user names can recur in different modules.
  let mut grouped : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  for (n, ci) in selected.toList do
    if let .quotInfo _ := ci then
      if n != `Quot then continue
    let some idx := source.getModuleIdxFor? n
      | throw (IO.userError s!"No defining module for {n}")
    let m := source.header.moduleNames[idx.toNat]!
    grouped := grouped.insert m ((grouped.getD m {}).insert n ci)
  IO.println s!"Source modules contributing to replay: {grouped.size}"
  (← IO.getStdout).flush
  let mut result ← mkEmptyEnvironment 0
  for m in source.header.moduleNames do
    if let some decls := grouped[m]? then
      let next ← Lean.Environment.replay decls result
      result := Lean.Environment.ofKernelEnv next.toKernelEnv
  for (n, ci) in selected.toList do
    let some checked := result.find? n
      | throw (IO.userError s!"Missing after replay: {n}")
    unless ci.type == checked.type && ci.value? true == checked.value? true do
      throw (IO.userError s!"Type or body mismatch after replay: {n}")
  IO.println "Every selected name, type and available body agrees after replay."
  IO.println "PASS: Lean kernel replay from an empty environment at trust level 0."
