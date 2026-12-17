import Init.Omega

namespace DendricDescent

variable {A V : Type}

def win (w : Nat → A) (i : Nat) : Nat → List A
  | 0 => []
  | k+1 => w i :: win w (i+1) k

theorem win_snoc (w : Nat → A) (i k : Nat) :
    win w i (k+1) = win w i k ++ [w (i+k)] := by
  induction k generalizing i with
  | zero => simp [win]
  | succ k ih =>
    change w i :: win w (i+1) (k+1) =
      (w i :: win w (i+1) k) ++ [w (i+(k+1))]
    rw [ih (i+1), List.cons_append]
    have h : i + 1 + k = i + (k + 1) := by omega
    rw [h]

def Recurs (w : Nat → A) (y : Nat → V) (T : A → V → V) : Prop :=
  ∀ i, y i = T (w i) (y (i+1))

def Determined (w : Nat → A) (y : Nat → V) (k : Nat) : Prop :=
  ∀ i j, win w i k = win w j k → y i = y j

def Edge (w : Nat → A) (k : Nat) (u : List A) (b a : A) : Prop :=
  ∃ i, w i = b ∧ win w (i+1) k = u ∧ w (i+1+k) = a

inductive RightPath (w : Nat → A) (k : Nat) (u : List A) : A → A → Prop
  | refl (a : A) : RightPath w k u a a
  | step {a a' a'' b : A} :
      Edge w k u b a → Edge w k u b a' →
      RightPath w k u a' a'' → RightPath w k u a a''

def WindowConnected (w : Nat → A) (k : Nat) : Prop :=
  ∀ i j, win w i k = win w j k →
    RightPath w k (win w i k) (w (i+k)) (w (j+k))

theorem sharedLeft (w : Nat → A) (y : Nat → V) (T : A → V → V)
    (hT : ∀ a x z, T a x = T a z → x = z) (hRec : Recurs w y T)
    {k : Nat} (hDet : Determined w y (k+1))
    {u : List A} {b a a' : A}
    (e : Edge w k u b a) (e' : Edge w k u b a') :
    ∃ i j, win w i (k+1) = u ++ [a] ∧
         win w j (k+1) = u ++ [a'] ∧ y i = y j := by
  obtain ⟨i, hbi, hui, hai⟩ := e
  obtain ⟨j, hbj, huj, haj⟩ := e'
  refine ⟨i+1, j+1, ?_, ?_, ?_⟩
  · rw [win_snoc, hui, hai]
  · rw [win_snoc, huj, haj]
  · apply hT b
    rw [← hbi, ← hRec i, hbi, ← hbj, ← hRec j]
    apply hDet
    simp [win, hbi, hbj, hui, huj]

theorem pathEqual (w : Nat → A) (y : Nat → V) (T : A → V → V)
    (hT : ∀ a x z, T a x = T a z → x = z) (hRec : Recurs w y T)
    {k : Nat} (hDet : Determined w y (k+1))
    {u : List A} {a a' : A} (p : RightPath w k u a a') :
    ∀ i j, win w i (k+1) = u ++ [a] →
        win w j (k+1) = u ++ [a'] → y i = y j := by
  induction p with
  | refl a =>
    intro i j hi hj
    exact hDet i j (hi.trans hj.symm)
  | step e e' _ ih =>
    intro i j hi hj
    obtain ⟨s, t, hs, ht, hst⟩ := sharedLeft w y T hT hRec hDet e e'
    exact (hDet i s (hi.trans hs.symm)).trans (hst.trans (ih t j ht hj))

theorem dropWindow (w : Nat → A) (y : Nat → V) (T : A → V → V)
    (hT : ∀ a x z, T a x = T a z → x = z) (hRec : Recurs w y T)
    {k : Nat} (hConn : WindowConnected w k) (hDet : Determined w y (k+1)) :
    Determined w y k := by
  intro i j hij
  exact pathEqual w y T hT hRec hDet (hConn i j hij) i j
    (win_snoc w i k) ((win_snoc w j k).trans (congrArg (· ++ [w (j+k)]) hij.symm))

theorem allStatesEqual (w : Nat → A) (y : Nat → V) (T : A → V → V)
    (hT : ∀ a x z, T a x = T a z → x = z) (hRec : Recurs w y T)
    (hConn : ∀ k, WindowConnected w k) (k : Nat) (hDet : Determined w y k) :
    ∀ i, y i = y 0 := by
  induction k with
  | zero => intro i; exact hDet i 0 rfl
  | succ k ih => exact ih (dropWindow w y T hT hRec (hConn k) hDet)

theorem labelsConstant (w : Nat → A) (y : Nat → V) (T : A → V → V)
    (hT : ∀ a x z, T a x = T a z → x = z)
    (hLabels : ∀ z a b, T a z = T b z → a = b)
    (hRec : Recurs w y T) (hConn : ∀ k, WindowConnected w k)
    (k : Nat) (hDet : Determined w y k) : ∀ i, w i = w 0 := by
  have hy := allStatesEqual w y T hT hRec hConn k hDet
  intro i
  apply hLabels (y 0)
  calc
    T (w i) (y 0) = y i := (congrArg (T (w i)) (hy (i+1)).symm).trans (hRec i).symm
    _ = y 0 := hy i
    _ = T (w 0) (y 0) := (hRec 0).trans (congrArg (T (w 0)) (hy 1))

#print axioms dropWindow
#print axioms allStatesEqual
#print axioms labelsConstant

end DendricDescent

