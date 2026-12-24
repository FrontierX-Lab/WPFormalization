import Papers.WP.Proof.RandomGeometry.V5BCNative.RawBlobDomain.RawCoordinates

/-! Literal corner-domain inequalities of BC (15), with the actual left/right
child order. No native-domain pullback is used as this definition. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def RawAdmissible : (s : Shape) → ℝ → Coordinates s → Prop :=
  BinaryTree.rec (fun θ _ => 0≤θ ∧ θ<Real.pi)
    (fun _ l r L R θ x =>
      0≤θ ∧ θ<Real.pi ∧
      0<(firstAngles l r x).1 ∧ (firstAngles l r x).1<Real.pi ∧
      0<(firstAngles l r x).2 ∧ (firstAngles l r x).2<Real.pi ∧
      Real.pi<(firstAngles l r x).1+(firstAngles l r x).2 ∧
      (firstAngles l r x).1+(firstAngles l r x).2+θ<2*Real.pi ∧
      L (Real.pi-(firstAngles l r x).2) (leftCoordinates l r x) ∧
      R (Real.pi-(firstAngles l r x).1) (rightCoordinates l r x))

theorem rawAdmissible_iff_strict (s : Shape) : ∀ (θ : ℝ) (x : Coordinates s),
    RawAdmissible s θ (rawCoordinates s x) ↔ StrictAdmissible θ s x := by
  induction s with
  | nil => intro θ x; rfl
  | node u l r hl hr =>
    cases u
    intro θ x
    change (0≤θ ∧ θ<Real.pi ∧
      0<Real.pi-(firstAngles l r x).2 ∧ Real.pi-(firstAngles l r x).2<Real.pi ∧
      0<Real.pi-(firstAngles l r x).1 ∧ Real.pi-(firstAngles l r x).1<Real.pi ∧
      Real.pi<(Real.pi-(firstAngles l r x).2)+(Real.pi-(firstAngles l r x).1) ∧
      (Real.pi-(firstAngles l r x).2)+(Real.pi-(firstAngles l r x).1)+θ<2*Real.pi ∧
      RawAdmissible l (Real.pi-(Real.pi-(firstAngles l r x).1))
        (rawCoordinates l (leftCoordinates l r x)) ∧
      RawAdmissible r (Real.pi-(Real.pi-(firstAngles l r x).2))
        (rawCoordinates r (rightCoordinates l r x))) ↔ _
    rw [hl,hr]
    simp only [sub_sub_cancel]
    change _ ↔ (0≤θ ∧ θ<Real.pi ∧
      0<(firstAngles l r x).1 ∧ 0<(firstAngles l r x).2 ∧
      θ<(firstAngles l r x).1+(firstAngles l r x).2 ∧
      (firstAngles l r x).1+(firstAngles l r x).2<Real.pi ∧
      StrictAdmissible (firstAngles l r x).1 l (leftCoordinates l r x) ∧
      StrictAdmissible (firstAngles l r x).2 r (rightCoordinates l r x))
    constructor
    · rintro ⟨h0,hπ,ha,haπ,hb,hbπ,hs,ht,hL,hR⟩
      exact ⟨h0,hπ,by linarith,by linarith,by linarith,by linarith,hL,hR⟩
    · rintro ⟨h0,hπ,ha,hb,ht,hs,hL,hR⟩
      exact ⟨h0,hπ,by linarith,by linarith,by linarith,by linarith,
        by linarith,by linarith,hL,hR⟩

theorem raw_cubicAngles (s : Shape) : ∀ (x : Coordinates s) (i : CubicIndex s),
    cubicAngles s (rawCoordinates s x) i = rawAnglePair (cubicAngles s x i) := by
  induction s with
  | nil => intro x i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro x i
    rcases i with _ | (i | i)
    · rfl
    · exact hl (leftCoordinates l r x) i
    · exact hr (rightCoordinates l r x) i

end WP.V5.Brownian.BC.CyclicReroot
