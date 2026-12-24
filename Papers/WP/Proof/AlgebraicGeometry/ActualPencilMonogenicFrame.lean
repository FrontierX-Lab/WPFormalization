import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameComparison

/-! Monogenic affine fibres and a reduced pole algebra on every original stable complex curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table

def MonogenicFibres {m g : ℕ} {t : Table (weight m g) ℂ} (h : Good none t) : Prop :=
  (∀ x : ℂ, Nonempty (PowerBasis ℂ
    (Carrier h (MvPolynomial.eval (fun i : Bool => if i then 1 else x))))) ∧
    _root_.IsReduced (Carrier h (MvPolynomial.eval (fun i : Bool => if i then 0 else 1)))

theorem MonogenicFibres.congr {m g : ℕ} {s t : Table (weight m g) ℂ} {h : Good none s}
    {h' : Good none t} (H : MonogenicFibres h) (he : s = t) : MonogenicFibres h' := by
  subst t
  exact H

def MonogenicParameter {m g : ℕ} (a : param m g →ₐ[ℂ] ℂ) : Prop :=
  MonogenicFibres ((universal_good (weight m g) none).map a.toRingHom)

open PencilLift CategoryTheory.Limits
namespace NodeChart
variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
local notation "O" => stableOpens F B
local notation "u" => stableTransition F B
local notation "v" => stablePower F B
local notation "L" => fun d => actualZariskiLinePowerSections O (v d) 1
local notation "D" => fun d => @actualZariskiLinePowerSections_nonvanishing (X F) (Fin B.size)
  O (v d) 1

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1800000 in
-- Take a regular affine value on the opposite chart and make this fibre the pole.
theorem regular_pole (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d) (s t : (L) d)
    (hc : (D) d s ⊔ (D) d t = ⊤) (ha : Params (p F) O (v d) s) :
    ∃ (m : ℕ) (C : Coordinates (X F)) (E : AffineFrame (p F) C (weight m g) none),
      MonogenicFibres (E.good rfl) := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : Flat (p F) := F.prestable.flat
  let _ : GeometricallyReduced (p F) := F.prestable.reduced
  let _ : IsReduced (X F) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (p F)
  let _ : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
  obtain ⟨_,⟨E⟩⟩ := pair_frame F B hr hd s t hc
  let _ := (affineGroundConstants (p F) ((D) d s)).hom.toAlgebra
  obtain ⟨b,hb⟩ := E.basisU
  let z := actualPositivePowerPencilCoordinate O (v d) s t
  obtain ⟨c,hc'⟩ := reduced_general z E.x b hb
  obtain ⟨w,hw,hz⟩ := pole_shift (p F) O (v d) (units F B d) s t hc c
  obtain ⟨m,⟨E'⟩⟩ := pair_frame F B hr hd s w hw
  refine ⟨m,_,E',projected_powers (p F) O (v d) (units F B d) s w
    (chart_affine F B hr hd s) (chart_affine F B hr hd w) hw ha E', ?_⟩
  apply projected_pole (p F) O (v d) (units F B d) s w (chart_affine F B hr hd s)
    (chart_affine F B hr hd w) hw E'
  exact reduced_translate z c hc' hz

set_option maxHeartbeats 1250000 in
-- The prescribed projections give an actual point and an isomorphism over the field.
include B in
theorem exists_monogenic_proj (hr : 2 < 2 * g + n) :
    ∃ (m : ℕ) (a : param m g →ₐ[ℂ] ℂ) (e : F.prestable.curve ≅ curve a),
      e.hom ≫ ground a = F.prestable.projection ∧ MonogenicParameter a := by
  let _ : IsProper (p F) := F.prestable.proper
  let _ : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (p F)]; infer_instance⟩
  let _ : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (p F)
  let _ : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (p F)
  let _ : IsNoetherian (X F) := ⟨⟩
  obtain ⟨d,hd,s,t,hc,ha⟩ := high_params (p F) O u
    (actualStableGeometricFamily_atWorstNodal F) (fun i => (B.opens i).property)
    (fun i j => (actualOpenFrameTransition O B.frame i j).isUnit)
    (actualStableComplexLogarithmicProj_affinePositiveCover F B hr)
  obtain ⟨m,C,E,hE⟩ := regular_pole F B hr hd s t hc ha
  obtain ⟨e,⟨he,_⟩,_⟩ := E.iso_of_point (E.point rfl) rfl
  exact ⟨m,E.point rfl,e,he,hE.congr (funext (E.point_apply rfl)).symm⟩

end NodeChart

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
