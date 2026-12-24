import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortActual

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))

open Set MulAction MeasureTheory Physical.Surgery
open scoped ENNReal
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
  {t : Fin n}
local notation "X" => BorderedWP.toMarkedClass ρ
local notation "r₀" z:max => Prod.snd (readWords (S := S₁) (X) z)


theorem single (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hl : R ≤ bound)
    {v u : MulAction.orbit (S₁).G w}
    (hv : r₀ v.val ∈ Ioo 0 R) (hu : r₀ u.val ∈ Ioo 0 R) : v = u := by
  let U := h.realized.some
  obtain ⟨a,b,he,ha,ha',hb⟩ := h.represent U v.property
  obtain ⟨x,y,hf,hx,_,hy⟩ := h.represent U u.property
  rw [← he] at hv
  rw [← hf] at hu
  apply Subtype.ext
  rw [← he,← hf]
  exact same_label hr ρ 0 t.succ a b x y ha' (ha.symm.trans hx) hb hy
    ⟨hv.1,hv.2.le.trans hl⟩ ⟨hu.1,hu.2.le.trans hl⟩

theorem reverse_length (a b : D₁) :
    physicalLength (ρ.val.hom (b⁻¹ * a⁻¹)) = physicalLength (ρ.val.hom (b * a)) := by
  have he : b⁻¹ * a⁻¹ = a * (b*a)⁻¹ * a⁻¹ := by group
  rw [he,map_mul,map_mul,map_inv,map_inv,CoreMarking.physicalLength_conjugate,length_inv]

theorem find_orbit (h : Ends (S₁) 0 t.succ w) {R : ℝ} (hl : R ≤ 1 / 2)
    (a b : D₁) (ha : pslConjugateOrInverse ((P₁).generator 0) a)
    (hb : pslConjugateOrInverse ((P₁).generator t.succ) b)
    (hL : physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 R) :
    ∃ v : MulAction.orbit (S₁).G w, r₀ v.val ∈ Ioo 0 R := by
  obtain ⟨K,hk,hk'⟩ := actual_neck hr ρ t a b ha hb (hL.2.trans_le hl)
  obtain ⟨u,hu⟩ := h.either K (hk.symm ▸ ha) (hk'.symm ▸ hb)
  rw [hk,hk'] at hu
  rcases hu with he|he
  · exact ⟨⟨_,u,he⟩,hL⟩
  refine ⟨⟨_,u,he⟩,?_⟩
  change physicalLength (ρ.val.hom (b⁻¹ * a⁻¹)) ∈ Ioo 0 R
  rwa [reverse_length hr ρ]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
