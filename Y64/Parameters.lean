import Y64.Scheme

/-! # Check the transcription of the published matrices

The three matrices Bᵢ displayed on page 10 of arXiv:0802.1425 are
specialized at N = 64 and √N = 8. We clear denominators by multiplying
by 16, so each entry is checked as an integer without rounded division.
B₀ and the row j = 0 in every matrix give the unit rule. -/
namespace Y64

def scaledPaper (i j h : Label) : ℕ :=
  let n := 64
  let r := 8
  let lo := n - 2*r
  let hi := n + 2*r
  match i.val, j.val with
  | 0, _ => if j = h then 16 else 0
  | _, 0 => if i = h then 16 else 0
  | 1, 1 => row4 (2*lo*(n-2)) (hi*(n-7*r+12)) (lo*(n-r-4)) (lo*(lo-4)) h
  | 1, 2 => row4 0 (hi*(n-r-4)) (lo*(n+r-4)) (n*(n-4)) h
  | 1, 3 => row4 0 (4*(lo-4)) (4*lo) 0 h
  | 2, 1 => row4 0 (hi*(n-r-4)) (lo*(n+r-4)) (n*(n-4)) h
  | 2, 2 => row4 (2*hi*(n-2)) (hi*(n+r-4)) (lo*(n+7*r+12)) (hi*(hi-4)) h
  | 2, 3 => row4 0 (4*hi) (4*(hi-4)) 0 h
  | 3, 1 => row4 0 (4*(lo-4)) (4*lo) 0 h
  | 3, 2 => row4 0 (4*hi) (4*(hi-4)) 0 h
  | _, _ => row4 (8*n-16) 0 0 (8*n-32) h

theorem paper_entries : ∀ i j h : Label, scaledPaper i j h = 16 * table i j h := by
  decide +kernel

theorem distinct_valencies : ∀ i j : Label, table i i 0 = table j j 0 → i = j := by
  decide +kernel

end Y64
