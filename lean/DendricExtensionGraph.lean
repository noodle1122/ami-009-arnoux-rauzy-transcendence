import DendricDescent

namespace DendricDescent

variable {A V : Type}

def Adj (w : Nat → A) (k : Nat) (u : List A) : Sum A A → Sum A A → Prop
  | .inl b, .inr a => Edge w k u b a
  | .inr a, .inl b => Edge w k u b a
  | _, _ => False

inductive GraphWalk (w : Nat → A) (k : Nat) (u : List A) : Sum A A → Sum A A → Prop
  | nil (v : Sum A A) : GraphWalk w k u v v
  | cons {v v' z : Sum A A} :
      Adj w k u v v' → GraphWalk w k u v' z → GraphWalk w k u v z

def Entry (w : Nat → A) (k : Nat) (u : List A) (a : A) : Sum A A → Prop
  | .inl b => Edge w k u b a
  | .inr c => a = c

theorem rightPathOfWalk_aux {w : Nat → A} {k : Nat} {u : List A}
    {v z : Sum A A} (p : GraphWalk w k u v z) :
    ∀ a c, Entry w k u a v → z = .inr c → RightPath w k u a c := by
  induction p with
  | nil v =>
    intro a c e hz
    subst v
    change a = c at e
    cases e
    exact .refl a
  | @cons v v' z hEdge _ ih =>
    intro a c e hz
    cases v with
    | inl b =>
      cases v' with
      | inl b' => exact False.elim hEdge
      | inr a' =>
        exact .step (b := b) e hEdge (ih a' c rfl hz)
    | inr a' =>
      cases v' with
      | inl b =>
        change a = a' at e
        subst a'
        exact ih a c hEdge hz
      | inr a'' => exact False.elim hEdge

theorem rightPathOfGraphWalk {w : Nat → A} {k : Nat} {u : List A} {a c : A}
    (p : GraphWalk w k u (.inr a) (.inr c)) : RightPath w k u a c :=
  rightPathOfWalk_aux p a c rfl rfl

def OccursVertex (w : Nat → A) (k : Nat) (u : List A) : Sum A A → Prop
  | .inl b => ∃ i, w i = b ∧ win w (i+1) k = u
  | .inr a => ∃ i, win w i k = u ∧ w (i+k) = a

def ExtensionConnected (w : Nat → A) (k : Nat) : Prop :=
  ∀ (u : List A) (a b : Sum A A),
    OccursVertex w k u a → OccursVertex w k u b → GraphWalk w k u a b

theorem windowConnectedOfExtensionConnected {w : Nat → A} {k : Nat}
    (h : ExtensionConnected w k) : WindowConnected w k := by
  intro i j hij
  exact rightPathOfGraphWalk
    (h (win w i k) (.inr (w (i+k))) (.inr (w (j+k)))
       ⟨i, rfl, rfl⟩ ⟨j, hij.symm, rfl⟩)

theorem labelsConstantOfExtensionConnected (w : Nat → A) (y : Nat → V)
    (T : A → V → V) (hT : ∀ a x z, T a x = T a z → x = z)
    (hLabels : ∀ z a b, T a z = T b z → a = b)
    (hRec : Recurs w y T) (hConn : ∀ k, ExtensionConnected w k)
    (k : Nat) (hDet : Determined w y k) : ∀ i, w i = w 0 :=
  labelsConstant w y T hT hLabels hRec
    (fun k => windowConnectedOfExtensionConnected (hConn k)) k hDet

#print axioms rightPathOfGraphWalk
#print axioms windowConnectedOfExtensionConnected
#print axioms labelsConstantOfExtensionConnected

end DendricDescent
