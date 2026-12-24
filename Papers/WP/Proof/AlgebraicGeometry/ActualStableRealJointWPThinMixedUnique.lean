import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedPeriod

/-! Two zero labels give at most one short orbit on a mixed surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

variable {n : ℕ} {R : CofiniteSurfaceGroup} {Q : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation Q L)

local notation "Λ" => BorderedWP.markedImage ρ
local notation "Δ" => linearGroup Λ
local notation "C" => classicalLift (Deck Λ) (And.right (Subtype.property Λ))
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.CoreMarking (physicalLength_conjugate)

theorem same {i j : Fin n} (hi : L i = 0) (hj : L j = 0)
    (a b x y : Deck R.val) (ha : pslConjugateOrInverse (Q.generator i) a)
    (hx : IsConj a x) (hb : pslConjugateOrInverse (Q.generator j) b)
    (hy : pslConjugateOrInverse (Q.generator j) y)
    (h : short ρ (b * a)) (h' : short ρ (y * x)) : label a b = label x y := by
  obtain ⟨z,hz⟩ := isConj_iff.mp hx.symm
  let d := z * y * z⁻¹
  have he : d * a = z * (y * x) * z⁻¹ := by unfold d; rw [← hz]; group
  have hd : short ρ (d * a) := by
    unfold short
    rw [he,map_mul,map_mul,map_inv,physicalLength_conjugate]
    exact h'
  have hs : lift ρ d ∈ primitiveParabolics Δ := by
    unfold d
    rw [map_mul,map_mul,map_inv]
    exact conj_pr ρ (labelled_pr ρ hj hy) _
  exact (pair ρ (labelled_pr ρ hi ha) (labelled_pr ρ hj hb) hs h hd).trans
    (label_eq.mpr ⟨z,hz.symm,rfl⟩).symm

open Leading Leading.Fixed Leading.Fixed.Trinion Set

variable {S : Fixed} {i j : Fin S.n} {w : S.Words}

theorem single (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w)
    {r : ℝ} (hl : r ≤ ShortExit.bound) (X : S.X) {v u : MulAction.orbit S.G w}
    (hv : (readWords X v.val).2 ∈ Ioo 0 r) (hu : (readWords X u.val).2 ∈ Ioo 0 r) :
    v = u := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep X
  let U := h.realized.some
  obtain ⟨a,b,he,ha,ha',hb⟩ := h.represent U v.property
  obtain ⟨x,y,hf,hx,_,hy⟩ := h.represent U u.property
  rw [← he] at hv
  rw [← hf] at hu
  apply Subtype.ext
  rw [← he,← hf]
  exact same σ hi hj a b x y ha' (ha.symm.trans hx) hb hy
    ⟨hv.1,hv.2.le.trans hl⟩ ⟨hu.1,hu.2.le.trans hl⟩

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
