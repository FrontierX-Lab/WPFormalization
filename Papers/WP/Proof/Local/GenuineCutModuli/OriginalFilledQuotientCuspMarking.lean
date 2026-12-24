import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFilledQuotientHomeomorph
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CuspMeridianMonodromy
import Papers.WP.Proof.Local.BorderedSource.ReferencePeripheralHomotopy

/-! The original labelled covering marking extends over the actual
filled punctures with every original labeled center fixed. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

local notation "π" => OrbitSurface.projection Δ
local notation "P" c:max => (cuspClassPrimitive Δ c).val

private theorem original_small_cusp_projected_word (c : ParabolicCuspClass Δ)
    {z : ℍ} (a : Δ) (p : Path z (a • z))
    (h : ∀ t, π (p t) ∈ originalSmallCusp Δ c) :
    ∃ (b : Δ) (m : ℤ), a = b*(P c)^m*b⁻¹ := by
  let x := π z
  let γ := Loops.projectedLoop Δ a p
  let e : π ⁻¹' {x} := ⟨z,rfl⟩
  obtain ⟨b,m,hb⟩ := original_cusp_loop_monodromy Δ c e (Path.refl x) γ h
  have hPath :
      Path.Homotopic.Quotient.mk ((Path.refl x).trans (γ.trans (Path.refl x).symm)) =
        Path.Homotopic.Quotient.mk γ := by
    rw [Path.refl_symm,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans]
    change (Path.Homotopic.Quotient.refl x).trans
      ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.refl x)) = _
    rw [Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
  change (Loops.fundamentalGroupEquiv Δ z (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((Path.refl x).trans (γ.trans (Path.refl x).symm))))).unop = _ at hb
  rw [hPath] at hb
  have hDeck := congrArg MulOpposite.unop (Loops.fundamentalGroupEquiv_projectedLoop Δ a p)
  exact ⟨b,m,hDeck.symm.trans hb⟩

/-- An original homeomorphic lift preserving the original primitive cusp
word classes has a filled extension fixing the corresponding centers. -/
theorem exists_original_filled_marking_fixing_cusp_centers
    (hArea : OrbitSurface.area Δ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ) (M : MulAut Δ)
    (hDeck : ∀ (d : Δ) z, F (d • z) = M d • F z)
    (hLabel : ∀ c : ParabolicCuspClass Δ, ∃ d : Δ,
      M (P c) = d*(P c)*d⁻¹ ∨ M (P c) = d*(P c)⁻¹*d⁻¹) :
    let f := originalSLOrbitHomeomorph Δ Δ F M hDeck
    ∃ E : FilledPoint Δ ≃ₜ FilledPoint Δ, (∀ x, E (oldPoint Δ x) = oldPoint Δ (f x)) ∧
      ∀ c : ParabolicCuspClass Δ, E (newPoint Δ c) = newPoint Δ c := by
  let f := originalSLOrbitHomeomorph Δ Δ F M hDeck
  have hProj (z : ℍ) : π (F z) = f (π z) :=
    (originalSLOrbitHomeomorph_projection Δ Δ F M hDeck z).symm
  obtain ⟨E,hE,hEnds⟩ := exists_original_filled_quotient_homeomorph Δ hArea f
  refine ⟨E,hE,fun c => ?_⟩
  have he : E (newPoint Δ c) ∈ AddedCenters Δ := by
    rw [← hEnds]
    exact mem_image_of_mem E (mem_range_self _)
  obtain ⟨c',hc'⟩ := he
  let A : Set FillDisk := {v | ‖v.val‖ < capHalfRadius}
  let U := centerChart Δ c' '' A
  have hU : IsOpen U := (centerChart_isOpenEmbedding Δ c').isOpenMap _
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  have hAt : newPoint Δ c' ∈ U := by
    let zero : FillDisk := ⟨0,by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
    refine ⟨zero,?_ ,?_⟩
    · simpa only [A,mem_ofPred_eq,zero,norm_zero] using half_pos (cuspDiskRadius_pos fillCut)
    · simp [centerChart,zero]
  have hTail (x : OrbitSurface Δ) (hx : oldPoint Δ x ∈ U) :
      x ∈ originalSmallCusp Δ c' := by
    obtain ⟨v,hv,he⟩ := hx
    have hNe : v.val ≠ 0 := by
      intro h
      simp only [centerChart,dite_eq_left h] at he
      change Sum.inr c' = Sum.inl x at he
      cases he
    let w : PuncturedDisk fillRadius := ⟨v.val,hNe,v.property⟩
    refine ⟨w,hv,?_⟩
    exact Sum.inl.inj ((centerChart_puncture Δ c' w).symm.trans he)
  let a := cuspClassPrimitive Δ c
  let z := UpperHalfPlane.I
  let p : Path z (a.val • z) := PathConnectedSpace.somePath _ _
  let p₀ : C(I,ℍ) := p.toContinuousMap
  have hp : p₀ 1 = a.val • p₀ 0 := by
    change p 1 = a.val • p 0
    rw [p.target,p.source]
  let q₀ := SubgroupLoops.projectedLoop Δ p₀ a.val hp
  have hA : newPoint Δ (Quotient.mk (parabolicCuspSetoid Δ) a) ∈ E ⁻¹' U := by
    change E (newPoint Δ (Quotient.mk (parabolicCuspSetoid Δ) a)) ∈ U
    rw [show Quotient.mk (parabolicCuspSetoid Δ) a = c from Quotient.out_eq c,← hc']
    exact hAt
  obtain ⟨q,hq,hqU⟩ := freelyHomotopic_in_original_cusp_neighborhood Δ q₀ p₀ rfl a.val hp
    a 1 1 (by simp) (E ⁻¹' U) (hU.preimage E.continuous) hA
  obtain ⟨p',hp',hEnd⟩ := FreeLoops.exists_lift_of_freelyHomotopic Δ q₀ q hq p₀ rfl a.val hp
  let Q : C(I,ℍ) := ⟨fun t => F (p' t),F.continuous.comp p'.continuous⟩
  have hEndQ : Q 1 = M a.val • Q 0 := by
    change F (p' 1) = M a.val • F (p' 0)
    rw [show p' 1 = a.val • p' 0 from hEnd,hDeck]
  let path : Path (Q 0) (M a.val • Q 0) := ⟨Q,rfl,hEndQ⟩
  have hPath (t : I) : π (path t) ∈ originalSmallCusp Δ c' := by
    apply hTail (π (path t))
    have ht := hqU t
    change E (oldPoint Δ (q.map t)) ∈ U at ht
    change oldPoint Δ (π (F (p' t))) ∈ U
    rw [hProj,show π (p' t) = q.map t from congrFun hp' t,← hE]
    exact ht
  obtain ⟨b,m,hm⟩ := original_small_cusp_projected_word Δ c' (M a.val) path hPath
  have hNe : M a.val ≠ 1 := fun h => a.property.1 (M.injective (h.trans (map_one M).symm))
  have hPrim (d : Δ) (k : ℕ) (hk : 2 ≤ k) : d^k ≠ M a.val := by
    intro hh
    apply a.property.2.2 (M.symm d) k hk
    apply M.injective
    simpa only [map_pow,M.apply_symm_apply] using hh
  have hPow : M a.val = (b*(P c')*b⁻¹)^m := by
    rw [hm]
    exact map_zpow (MulAut.conj b) (P c') m
  have hConj : ∃ d : Δ, M a.val = d*(P c')*d⁻¹ ∨ M a.val = d*(P c')⁻¹*d⁻¹ := by
    rcases primitive_zpow_exponent _ _ hNe hPrim m hPow with h | h
    · exact ⟨b,Or.inl (by simpa only [h,zpow_one] using hm)⟩
    · exact ⟨b,Or.inr (by simpa only [h,zpow_neg_one] using hm)⟩
  have h₁ := cuspRegion_eq_of_conjugate_or_inverse Δ (1 / 4) (P c) (M a.val) (hLabel c)
  have h₂ := cuspRegion_eq_of_conjugate_or_inverse Δ (1 / 4) (P c') (M a.val) hConj
  have hCc : c = c' := by
    rw [← Quotient.out_eq c,← Quotient.out_eq c']
    exact Quotient.sound (h₁.trans h₂.symm)
  exact hc'.symm.trans (congrArg (newPoint Δ) hCc.symm)

end WP.V5.Local.MarkedReference
