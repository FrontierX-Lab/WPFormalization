import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.GeodesicBoundary
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Geometry.Classical.ParabolicCoreTail
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! A noncyclic original convex core has nonempty interior. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.CoreCover WP.V5.Local.ClusterHulls
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicMargulis WP.External.ShortSupportingPieceGeometry

/-- A free discrete group that preserves a physical complete line is cyclic
if it contains a hyperbolic element. -/
private theorem cyclic_of_preserves_physical_line
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (γ : D) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (P : SL(2, ℝ))
    (hAll : ∀ (η : D) (t : ℝ), (η : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P)) :
    IsCyclic D := by
  let e := MulAut.conj P⁻¹
  have hDiag (η : D) : e η.val 0 1 = 0 ∧ e η.val 1 0 = 0 := by
    let M : SL(2, ℝ) := P⁻¹ * η * P
    have hm (t : ℝ) : M • axis t ∈ range axis := by
      obtain ⟨s,hs⟩ := hAll η t
      exact ⟨s,by
        have he := congrArg (fun w : ℍ => P⁻¹ • w) hs
        simpa only [M,conjugateAxis,mul_smul,inv_smul_smul] using he⟩
    have ht : 2 ≤ |Matrix.trace M.val| := by
      have he : Matrix.trace M.val = Matrix.trace (η : SL(2, ℝ)).val := by
        simpa only [M,inv_inv] using trace_conjugate (η : SL(2, ℝ)) P⁻¹
      rw [he]
      exact abs_trace_ge_two_of_mem D η η.property
    have hh := offDiagonal_zero_of_diameter M ht (diameter_of_axis_range M hm)
    simpa only [M,e,MulAut.conj_apply,inv_inv] using hh
  have hComm (η : D) : Commute η γ := by
    change η * γ = γ * η
    apply Subtype.ext
    change η.val * γ.val = γ.val * η.val
    apply e.injective
    rw [map_mul,map_mul]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,(hDiag η).1,(hDiag η).2,
        (hDiag γ).1,(hDiag γ).2,mul_comm]
  obtain ⟨δ,_,_,_,_,_,_,hCenter⟩ := exists_primitive_root_with_centralizer D γ hγ
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨δ,le_antisymm le_top ?_⟩
  intro η _
  obtain ⟨n,hn⟩ := (hCenter η).mp (hComm η)
  exact Subgroup.mem_zpowers_iff.mpr ⟨n,hn.symm⟩

/-- The unmodified closed hull of the original axes has interior for any
free discrete noncyclic group with its coherent lift. -/
theorem coreDomain_interior_nonempty_of_noncyclic
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hnc : ¬ IsCyclic Γ) :
    (interior (coreDomain Γ)).Nonempty := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
  have hncSL : ¬ IsCyclic l.group := fun h => hnc (l.equivalence.isCyclic.mp h)
  obtain ⟨γ,hγ⟩ := WP.V5.Stage1.ParabolicCoreTailClassical.exists_actual_hyperbolic_of_noncyclic
    l.group hncSL
  let g := l.equivalence γ
  let P := Classification.conjugator γ.val hγ
  let a := conjugateAxis P
  let p := a 0
  let q := a 1
  have hIso : Isometry a := isometry_conjugateAxis P
  have hLen : 0 < translationLength γ.val := Classification.translationLength_pos γ.val hγ
  have hTrans (t : ℝ) : (g : PSL2) • a t = a (t + translationLength γ.val) := by
    change (l.equivalence γ).val • a t = _
    rw [← l.projects γ]
    exact Classification.hyperbolicAxis_translates γ.val hγ t
  have hAx : IsAxial g.val := ⟨a,hIso,translationLength γ.val,hLen,hTrans⟩
  have hLine : range a ⊆ coreDomain Γ := by
    rw [← axisSet_eq_range g.val a hIso (translationLength γ.val) hLen hTrans]
    exact axisSet_subset_core Γ g.val g.property hAx
  have hMove : ∃ (η : l.group) (t : ℝ), (η : SL(2, ℝ)) • a t ∉ range a := by
    by_contra! hAll
    exact hncSL (cyclic_of_preserves_physical_line l.group γ hγ P hAll)
  obtain ⟨η,t,ht⟩ := hMove
  let r := (η : SL(2, ℝ)) • a t
  have hp : p ∈ coreDomain Γ := hLine (mem_range_self 0)
  have hq : q ∈ coreDomain Γ := hLine (mem_range_self 1)
  have hr : r ∈ coreDomain Γ :=
    core_invariant Γ l η (a t) (hLine (mem_range_self t))
  have hpq : klein p ≠ klein q :=
    fun he => zero_ne_one (hIso.injective (klein_injective he))
  obtain ⟨f,_,hf⟩ := exists_affine_of_isLine (show IsLine (range a) from ⟨a,hIso,rfl⟩)
  have hfp : f (klein p) = 0 := (hf p).mpr (mem_range_self 0)
  have hfq : f (klein q) = 0 := (hf q).mpr (mem_range_self 1)
  have hfr : f (klein r) ≠ 0 := fun he => ht ((hf r).mp he)
  let Q : Fin 3 → ℂ := ![klein p,klein q,klein r]
  have hi : AffineIndependent ℝ Q := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro h
    have hs := Collinear.mem_affineSpan_of_mem_of_ne h (p₁ := klein p) (p₂ := klein q)
      (p₃ := klein r) (by simp) (by simp) (by simp) hpq
    obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hs
    apply hfr
    rw [← hs,ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring,hfp,hfq]
    ring
  have hSpanQ : affineSpan ℝ (range Q) = ⊤ :=
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Complex.finrank_real_complex])
  let C := klein '' coreDomain Γ
  have hsQ : range Q ⊆ C := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨p,hp,rfl⟩
    · exact ⟨q,hq,rfl⟩
    · exact ⟨r,hr,rfl⟩
  have hTop : affineSpan ℝ C = ⊤ := top_le_iff.mp (hSpanQ ▸ affineSpan_mono ℝ hsQ)
  have hConv : Convex ℝ C := by
    change Convex ℝ (klein '' closedGeodesicHull (axialUnion Γ))
    rw [klein_closedGeodesicHull_eq_ideal _ (axialUnion_covered_by_complete_lines Γ)]
    exact ((convex_convexHull ℝ _).closure).inter (convex_ball _ _)
  obtain ⟨z,hz⟩ := hConv.interior_nonempty_iff_affineSpan_eq_top.mpr hTop
  obtain ⟨w,_,hw⟩ := interior_subset hz
  refine ⟨w,?_⟩
  have hPre : klein ⁻¹' C = coreDomain Γ := preimage_image_eq _ klein_injective
  rw [← hPre, ← klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    klein_chart_openEmbedding.continuous]
  change klein w ∈ interior C
  rwa [hw]

end WP.V5.Stage1.FGCore
