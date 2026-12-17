import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Init.Omega

namespace FirstCrossing

def records (M : Nat → Nat) (N : Nat) : Finset Nat :=
  (Finset.range N).filter (fun i => M i < M (i+1))

theorem recordBudget (M : Nat → Nat) (A N : Nat)
    (_mono : ∀ i, M i ≤ M (i+1)) (step : ∀ i, M (i+1) ≤ M i+A) :
    M N ≤ M 0 + A * (records M N).card := by
  induction N with
  | zero => simp [records]
  | succ n ih =>
    have hn : n ∉ records M n := by simp [records]
    rw [records, Finset.range_add_one, Finset.filter_insert]
    by_cases h : M n < M (n+1)
    · simp only [h, ite_true]
      change M (n+1) ≤ M 0 + A * (insert n (records M n)).card
      rw [Finset.card_insert_of_notMem hn, Nat.mul_succ]
      have hs := step n
      omega
    · simp only [h, ite_false]
      change M (n+1) ≤ M 0 + A * (records M n).card
      omega

theorem firstSuccCrossing (M : Nat → Nat) (T : Nat) (h0 : M 0 < T)
    (hex : ∃ n, T ≤ M n) :
    ∃ N, M N < T ∧ T ≤ M (N+1) := by
  obtain ⟨n,hn⟩ := hex
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : T ≤ M n
    · exact ih h
    · exact ⟨n, by omega, hn⟩

theorem distinctRecordStates {V : Type} (y : Nat → V) (M : Nat → Nat)
    (b : V → Nat) (mono : Monotone M)
    (below : ∀ i, b (y i) ≤ M i)
    (newPeak : ∀ i, M i < M (i+1) → M (i+1) ≤ b (y (i+1)))
    {i j : Nat} (hi : M i < M (i+1)) (hj : M j < M (j+1))
    (hy : y (i+1) = y (j+1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 : M (i+1) ≤ M j := mono (by omega)
    have h2 := newPeak j hj
    rw [← hy] at h2
    have h3 := below (i+1)
    omega
  · have h1 : M (j+1) ≤ M i := mono (by omega)
    have h2 := newPeak i hi
    rw [hy] at h2
    have h3 := below (j+1)
    omega

theorem boundedByFirstCrossing {V : Type} (y : Nat → V) (M : Nat → Nat)
    (b : V → Nat) (A T : Nat) (W : Finset Nat) (tag : Nat → Nat)
    (mono : Monotone M) (step : ∀ i, M (i+1) ≤ M i+A)
    (below : ∀ i, b (y i) ≤ M i)
    (newPeak : ∀ i, M i < M (i+1) → M (i+1) ≤ b (y (i+1)))
    (hbudget : M 0 + A * W.card < T)
    (hTag : ∀ i, tag i ∈ W)
    (collapse : ∀ N, M N ≤ T+A → ∀ i j, i ≤ N → j ≤ N →
      tag i = tag j → y i = y j) :
    ∀ N, M N < T := by
  intro n
  by_contra h
  have h0 : M 0 < T := by omega
  obtain ⟨N,hpre,hpost⟩ := firstSuccCrossing M T h0 ⟨n, by omega⟩
  have hover : M (N+1) ≤ T+A := by
    have hs := step N
    omega
  have hr : (records M (N+1)).card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun i => tag (i+1))
    · intro i _
      exact hTag (i+1)
    · intro i hi j hj hij
      have hi' : i < N+1 ∧ M i < M (i+1) := by simpa [records] using hi
      have hj' : j < N+1 ∧ M j < M (j+1) := by simpa [records] using hj
      have hy := collapse (N+1) hover (i+1) (j+1) (by omega) (by omega) hij
      exact distinctRecordStates y M b mono below newPeak hi'.2 hj'.2 hy
  have hb := recordBudget M A (N+1) (fun i => mono (by omega)) step
  have hm := Nat.mul_le_mul_left A hr
  omega

#print axioms recordBudget
#print axioms firstSuccCrossing
#print axioms distinctRecordStates
#print axioms boundedByFirstCrossing

end FirstCrossing



