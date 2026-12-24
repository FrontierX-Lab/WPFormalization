import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.RawLift
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.SimpleAxis
import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeCyclic.MatrixPowers
import Papers.WP.Proof.Geometry.AxialPowerNormalizer

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeSeparation
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set
open WP.Geometry.HyperbolicModel.Axial Classification Uniqueness

lemma source_axis_range_eq_hyperbolic (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    (α : C.Primitive) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (C.representative α).deck.val z = M • z) :
    range (C.representative α).axis = range (hyperbolicAxis M
      (WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic S C α M hM)) := by
  apply range_axis_eq M _ (C.representative α).axis (C.representative α).isometry
    (C.representative α).period (C.representative α).period_pos
  intro t
  rw [←hM]
  exact (C.representative α).translates t

lemma source_canonical_axis_intersection_power (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (B.curves.representative α).deck.val z = M • z)
    (δ : B.surface.Γ) (N : SL(2, ℝ)) (hN : ∀ z : ℍ, δ.val z = N • z)
    (s t : ℝ)
    (he : hyperbolicAxis M (WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic
      B.surface B.curves α M hM) s =
      N • hyperbolicAxis M (WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic
        B.surface B.curves α M hM) t) :
    ∃ n : ℤ, δ = (B.curves.representative α).deck^n := by
  let hH := WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  have hrange := source_axis_range_eq_hyperbolic B.surface B.curves α M hM
  have hs : hyperbolicAxis M hH s ∈ range (B.curves.representative α).axis := by
    rw [hrange]
    exact mem_range_self s
  have ht : hyperbolicAxis M hH t ∈ range (B.curves.representative α).axis := by
    rw [hrange]
    exact mem_range_self t
  obtain ⟨s',hs'⟩ := hs
  obtain ⟨t',ht'⟩ := ht
  apply WP.V5.Stage1.CollarLifted.actual_simple_axis_intersection_deck_power B α hsimple δ s' t'
  rw [ht',hN,←he,←hs']

/-- Conjugate-power equality of actual ACTIONS already suffices for the
axis intersection; no equality of chosen SL representatives is assumed. -/
lemma axis_intersection_of_action_conjugate_power (A B : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (n : ℤ)
    (hc : ∀ z : ℍ, (B⁻¹*A*B) • z = A^n • z) :
    ∃ s t : ℝ, hyperbolicAxis A hA s = B • hyperbolicAxis A hA t := by
  have hn : n ≠ 0 := by
    intro hn
    have hh := hc (B⁻¹ • hyperbolicAxis A hA 0)
    rw [hn,zpow_zero,one_smul] at hh
    have he := congrArg (fun z : ℍ => B • z) hh
    simp only [mul_smul,smul_inv_smul] at he
    rw [hyperbolicAxis_translates] at he
    have hp := (isometry_hyperbolicAxis A hA).injective he
    simp only [zero_add] at hp
    exact (translationLength_pos A hA).ne' hp
  let a := hyperbolicAxis A hA
  let L := translationLength A
  have ha : Isometry a := isometry_hyperbolicAxis A hA
  have hL : 0 < L := translationLength_pos A hA
  have hF : Isometry (fun t => B⁻¹ • a t) := (isometry_smul ℍ B⁻¹).comp ha
  have htrans (t : ℝ) : A^n • (B⁻¹ • a t) = B⁻¹ • a (t+L) := by
    rw [←hc]
    simp only [mul_smul,smul_inv_smul]
    rw [hyperbolicAxis_translates]
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hnR : (n : ℝ) < 0 := by exact_mod_cast hn
    have ha' : Isometry (fun t => a (-t)) :=
      ha.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have ht (t : ℝ) : A^n • a (-t) = a (-(t+(-(n : ℝ))*L)) := by
      rw [PrimitiveRoots.zpow_smul_axis A a L (hyperbolicAxis_translates A hA)]
      congr 1
      ring
    obtain ⟨r,hr⟩ := WP.Geometry.HyperbolicModel.FreeLoops.axes_eq_shift (A^n)
      (fun t => a (-t)) (fun t => B⁻¹ • a t) ha' hF
      ((-(n : ℝ))*L) L (mul_pos (neg_pos.mpr hnR) hL) hL ht htrans
    refine ⟨0,-r,?_⟩
    have he := congrArg (fun z : ℍ => B • z) (hr 0)
    simpa only [zero_add,smul_inv_smul] using he
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨r,hr⟩ := WP.Geometry.HyperbolicModel.FreeLoops.axes_eq_shift (A^n)
      a (fun t => B⁻¹ • a t) ha hF ((n : ℝ)*L) L
      (mul_pos hnR hL) hL (PrimitiveRoots.zpow_smul_axis A a L
        (hyperbolicAxis_translates A hA) n) htrans
    refine ⟨0,r,?_⟩
    have he := congrArg (fun z : ℍ => B • z) (hr 0)
    simpa only [zero_add,smul_inv_smul] using he

end WP.V5.Stage1.NativeSeparation
