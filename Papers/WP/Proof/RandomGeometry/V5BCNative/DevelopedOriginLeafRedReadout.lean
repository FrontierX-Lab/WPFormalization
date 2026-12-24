import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginAllLeafStems
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedGraphBorel

/-! Canonical red readout for the actual original terminal leaf rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead CyclicReroot VertexRoot
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1 WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicMargulis

private theorem frame_mul (Γ : Subgroup SL(2,ℝ)) (P : SL(2,ℝ)) (a b : Γ) :
    inFrame P ((a*b:Γ):SL(2,ℝ)) = inFrame P (a:SL(2,ℝ)) * inFrame P (b:SL(2,ℝ)) := by
  simp only [inFrame,Subgroup.coe_mul]
  group

private theorem bottomLeft_ne_zero_mul_of_zero {A B : SL(2,ℝ)}
    (ha : A 1 0 ≠ 0) (hb : B 1 0 = 0) : (A*B) 1 0 ≠ 0 := by
  have hDet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 :=
    by simpa only [Matrix.det_fin_two] using B.det_coe
  have hB : B 0 0 ≠ 0 := by
    intro h
    simp [h,hb] at hDet
  change (A.val*B.val) 1 0 ≠ 0
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,hb,mul_zero,add_zero] using mul_ne_zero ha hB

/-- If an actual physical point has a red representative, its canonical
jointly Borel origin lift is itself on the same physical red frontier. -/
theorem finiteOriginLift_redFrontier_of_orbit (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (z : ℍ) :
    let R := F.realize t
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    (∃ a : Deck Γ, P⁻¹ • ((a:PSL2) • z) ∈ frontier (originHeightCell R.cusps.lift.group P)) →
      P⁻¹ • finiteOriginLift F (t,z) ∈ frontier (originHeightCell R.cusps.lift.group P) := by
  intro R Γ P hOrig
  let l := R.cusps.lift
  let w := finiteOriginLift F (t,z)
  let q : ℍ := P⁻¹ • w
  obtain ⟨c,hc⟩ := hOrig
  let r : ℍ := P⁻¹ • ((c:PSL2) • z)
  have hProj : projection Γ w = projection Γ z := projection_finiteOriginLift F (t,z)
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ w z).mp hProj
  let b := l.equivalence.symm (c*d)
  have hW : (b:SL(2,ℝ)) • w = (c:PSL2) • z := by
    have he : (l.equivalence b : PSL2) = ((c*d:Deck Γ):PSL2) :=
      congrArg Subtype.val (l.equivalence.apply_symm_apply (c*d))
    have h : (d:PSL2) • w = z := hd
    rw [←CoherentLift.lift_action (Deck Γ) l b w,he,Subgroup.coe_mul,mul_smul,h]
  have hFrame (a : l.group) : inFrame P (a:SL(2,ℝ)) • q = P⁻¹ • ((a:SL(2,ℝ)) • w) := by
    unfold q inFrame
    rw [mul_smul,mul_smul,smul_inv_smul]
  have hB : inFrame P (b:SL(2,ℝ)) • q = r := by rw [hFrame,hW]
  have hQ : q ∈ originHeightCell l.group P := by
    intro a
    rw [hFrame]
    exact (finiteOriginLift_mem_originSection F (t,z)).2.1 a
  have ⟨hR,a,ha,hTie⟩ := (finiteOrigin_actual_red_frontier_iff_deck_tie t R r).mp hc
  change (inFrame P (a:SL(2,ℝ))) 1 0 ≠ 0 at ha
  change (inFrame P (a:SL(2,ℝ)) • r).im = r.im at hTie
  have hBack : inFrame P ((b⁻¹:l.group):SL(2,ℝ)) • r = q := by
    rw [←hB,←mul_smul,←frame_mul,inv_mul_cancel]
    simp [inFrame]
  have hEq : r.im = q.im := by
    have h₁ := hQ b
    have h₂ := hR b⁻¹
    rw [hB] at h₁
    rw [hBack] at h₂
    exact le_antisymm h₁ h₂
  apply (finiteOrigin_actual_red_frontier_iff_deck_tie t R q).mpr
  refine ⟨hQ,?_⟩
  by_cases hb : (inFrame P (b:SL(2,ℝ))) 1 0 = 0
  · refine ⟨a*b,?_ ,?_⟩
    · rw [frame_mul]
      exact bottomLeft_ne_zero_mul_of_zero ha hb
    · rw [frame_mul,mul_smul,hB,hTie,hEq]
  · exact ⟨b,hb,by rw [hB,hEq]⟩

/-- The canonical origin-frame point is Borel jointly in the original
tree, chart address, and point of that chart. -/
theorem measurable_finiteOriginChartReadout {X : Type*} [MeasurableSpace X]
    (F : ClassicalFiniteGeometrySource) (t : X → StrictFiniteTree 0) (ht : Measurable t)
    (v : ∀ x, Vertex (.inl (t x).val)) (hv : Measurable (fun x => (v x).val))
    (z : X → ℍ) (hz : Measurable z) :
    Measurable (fun x =>
      (finiteOriginUnitFrame (t x) (F.realize (t x)))⁻¹ •
        finiteOriginLift F (t x,(F.realize (t x)).geometry.atlas.chart (v x) • z x)) := by
  let e (x : X) : Code := .inl (t x).val
  have he : Measurable e := (measurable_inl.comp measurable_subtype_coe).comp ht
  have hZ := CodeCoordinates.measurable_actual_developed_point_family e he
    (fun x => (F.realize (t x)).geometry.atlas) v hv z hz
  letI : MeasurableSpace SL(2,ℝ) := borel SL(2,ℝ)
  letI : BorelSpace SL(2,ℝ) := ⟨rfl⟩
  exact ((measurable_finiteOriginUnitFrame F).inv.comp ht).smul
        ((measurable_finiteOriginLift F).comp (ht.prodMk hZ))

/-- Each original folded leaf ray has its exact representative on the
true red graph inside the one-period Borel section used by the original
full-area law. -/
theorem actual_finiteLeaf_terminal_ray_red_readout (hBC : ClassicalBCOldRootDelaunay)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (i : LeafIndex t.val.1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let v := actualLeafVertex t.val i
    ∃ y : ℝ, 0 < y ∧ ∀ z : ℍ, z.re = 1/2 → y ≤ z.im →
      let w := P⁻¹ • finiteOriginLift F (t,R.geometry.atlas.chart v • z)
      w.re ∈ Ico (0:ℝ) 1 ∧ w.im = finiteOriginRedHeight F (t,w.re) := by
  intro R P v
  let l := R.cusps.lift
  let := R.cusps.discrete
  let := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  obtain ⟨y,hy,hRay⟩ := actual_finiteLeaf_terminal_ray_on_originFrontier hBC F t hN i
  refine ⟨y,hy,fun z hz hY => ?_⟩
  let s : ℍ := R.geometry.atlas.chart v • z
  have hF := finiteOriginLift_redFrontier_of_orbit F t s (hRay z hz hY)
  change (P⁻¹ • finiteOriginLift F (t,s)) ∈ frontier (originHeightCell l.group P) at hF
  rw [frontier_originHeightCell_eq_red_graph l.group P p hp hForm] at hF
  exact ⟨(finiteOriginLift_mem_originSection F (t,s)).1,hF⟩

end WP.V5.Brownian.BC
