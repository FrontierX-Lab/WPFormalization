import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.RedConverse

/-! Literal coordinate doubling recovers the ordinary pi-angle cell from
the actual red-rooted half-angle blob domain, including theta0 and nil.
No volume/Jacobian or coefficient identity is assumed by this definition. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def doubleCoordinates (s : Shape) (x : Coordinates s) : Coordinates s :=
  fun i => (2*(x i).1,2*(x i).2)

theorem double_first (l r : Shape) (x : Coordinates (.node () l r)) :
    firstAngles l r (doubleCoordinates (.node () l r) x) =
      (2*(firstAngles l r x).1,2*(firstAngles l r x).2) := rfl

theorem double_left (l r : Shape) (x : Coordinates (.node () l r)) :
    leftCoordinates l r (doubleCoordinates (.node () l r) x) = doubleCoordinates l (leftCoordinates l r x) := rfl

theorem double_right (l r : Shape) (x : Coordinates (.node () l r)) :
    rightCoordinates l r (doubleCoordinates (.node () l r) x) = doubleCoordinates r (rightCoordinates l r x) := rfl

theorem strict_double_iff (s : Shape) : ∀ (θ : ℝ) (x : Coordinates s),
    StrictAdmissible (2*θ) s (doubleCoordinates s x) ↔
      StrictAdmissible θ s x ∧ θ<Real.pi/2 ∧
        ∀ i : CubicIndex s, (cubicAngles s x i).1+(cubicAngles s x i).2<Real.pi/2 := by
  induction s with
  | nil =>
    intro θ x
    constructor
    · rintro ⟨h0,hπ⟩
      exact ⟨⟨by linarith,by linarith [Real.pi_pos]⟩,by linarith,fun i => Empty.elim i⟩
    · rintro ⟨⟨h0,_⟩,hπ,_⟩
      exact ⟨by linarith,by linarith⟩
  | node u l r hl hr =>
    cases u
    intro θ x
    rw [StrictAdmissible,double_first,double_left,double_right]
    change (0≤2*θ ∧ 2*θ<Real.pi ∧
      0<2*(firstAngles l r x).1 ∧ 0<2*(firstAngles l r x).2 ∧
      2*θ<2*(firstAngles l r x).1+2*(firstAngles l r x).2 ∧
      2*(firstAngles l r x).1+2*(firstAngles l r x).2<Real.pi ∧
      StrictAdmissible (2*(firstAngles l r x).1) l (doubleCoordinates l (leftCoordinates l r x)) ∧
      StrictAdmissible (2*(firstAngles l r x).2) r (doubleCoordinates r (rightCoordinates l r x))) ↔ _
    rw [hl,hr]
    constructor
    · rintro ⟨h0,hπ,ha,hb,hθsum,hsum,⟨hL,hLa,hLH⟩,⟨hR,hRb,hRH⟩⟩
      refine ⟨⟨by linarith,by linarith [Real.pi_pos],by linarith,by linarith,
        by linarith,by linarith [Real.pi_pos],hL,hR⟩,by linarith,?_⟩
      intro i
      rcases i with i | i | i
      · change (firstAngles l r x).1+(firstAngles l r x).2<Real.pi/2
        linarith
      · exact hLH i
      · exact hRH i
    · rintro ⟨⟨h0,hπ,ha,hb,hθsum,hsum,hL,hR⟩,hθ,H⟩
      have hH := H (Sum.inl ())
      change (firstAngles l r x).1+(firstAngles l r x).2<Real.pi/2 at hH
      refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
        ⟨hL,by linarith,?_⟩,⟨hR,by linarith,?_⟩⟩
      · intro i; exact H (Sum.inr (Sum.inl i))
      · intro i; exact H (Sum.inr (Sum.inr i))

theorem redIncoming_associatedCount_pos (s : Shape) : 0<associatedCount (redIncomingPatch s) := by
  rw [associatedCount_eq]
  simp [redIncomingPatch,redBit]

theorem redIncoming_blobCell_double_iff (s : Shape) (x : Coordinates s) :
    BlobPatchCell (redIncomingPatch s) x ↔ StrictAdmissible 0 s (doubleCoordinates s x) := by
  constructor
  · intro h
    have hfree : StrictAdmissible 0 s x := by
      simpa [patchIncomingType,RootPortRed,redIncomingPatch] using h.1
    have hd := (strict_double_iff s 0 x).mpr
      ⟨hfree,by linarith [Real.pi_pos],redIncoming_blobCell_half s x h⟩
    simpa only [mul_zero] using hd
  · intro h
    have hh := (strict_double_iff s 0 x).mp (by simpa only [mul_zero] using h)
    have hroot : StrictAdmissible (patchIncomingType (redIncomingPatch s)) s x := by
      simpa [patchIncomingType,RootPortRed,redIncomingPatch] using hh.1
    exact ⟨hroot,redIncoming_associatedCount_pos s,(redIncoming_rules_iff_half s x hh.1).mpr hh.2.2⟩

end WP.V5.Brownian.BC.CyclicReroot
