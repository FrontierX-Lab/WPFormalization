import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLiftCharts

/-! Upstairs monodromy of loops entirely in an original physical cusp chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The whole genuine class chart factors through the same cyclic covering
associated with its chosen primitive parabolic representative. -/
def originalCuspCyclicChart (c : ParabolicCuspClass Γ) :
    C(PuncturedDisk fillRadius, OrbitSurface (Subgroup.zpowers
      ((cuspClassPrimitive Γ c).val : SL(2,ℝ)))) :=
  ⟨_,continuous_subtype_val.comp (cyclicCuspDiskHomeomorph
    (cuspClassFrame Γ c) (cuspClassPrimitive Γ c).val (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) fillCut fillCut_pos).symm.continuous⟩

theorem originalCuspCyclicChart_mk (c : ParabolicCuspClass Γ) (w : PuncturedDisk fillRadius) :
    cuspInclusion Γ (cuspClassPrimitive Γ c).val (originalCuspCyclicChart Γ c w) =
      classDiskMap Γ fillCut fillCut_pos c w := rfl

private theorem monodromy_subgroup_at_same_lift (K : Subgroup SL(2,ℝ)) (hK : K ≤ Γ)
    {x : OrbitSurface K} (e : OrbitSurface.projection K ⁻¹' {x})
    (γ : Path.Homotopic.Quotient x x) :
    letI : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
    letI : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
    let f := SubgroupLoops.inclusion K Γ hK
    let e' : OrbitSurface.projection Γ ⁻¹' {f x} := ⟨e.val, congrArg f e.property⟩
    let a := ((Loops.projection_isQuotientCoveringMap K).fundamentalGroupToMulOpposite e γ).unop
    let hp := Loops.projection_isQuotientCoveringMap Γ
    hp.isCoveringMap.monodromy (γ.map f) e' = hp.toPermFiber (f x) ⟨a.val,hK a.property⟩ e' := by
  letI : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  letI : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  let f := SubgroupLoops.inclusion K Γ hK
  let e' : OrbitSurface.projection Γ ⁻¹' {f x} := ⟨e.val, congrArg f e.property⟩
  let hc := Loops.projection_isQuotientCoveringMap K
  let hp := Loops.projection_isQuotientCoveringMap Γ
  let d := hc.isCoveringMap.monodromy γ e
  let d' : OrbitSurface.projection Γ ⁻¹' {f x} := ⟨d.val,congrArg f d.property⟩
  let a := (hc.fundamentalGroupToMulOpposite e γ).unop
  change hp.isCoveringMap.monodromy (γ.map f) e' =
    hp.toPermFiber (f x) ⟨a.val,hK a.property⟩ e'
  have hLift := hc.isCoveringMap.map_liftPathQuotient γ e
  have hm := hp.isCoveringMap.monodromy_eq_of_map_eq (γ := γ.map f)
    (ex := e') (ey := d') (hc.isCoveringMap.liftPathQuotient γ e) (by
      change (hc.isCoveringMap.liftPathQuotient γ e).map
        (f.comp ⟨OrbitSurface.projection K,hc.continuous⟩) = _
      rw [Path.Homotopic.Quotient.map_comp,hLift,Path.Homotopic.Quotient.map_cast])
  rw [hm]
  apply Subtype.ext
  exact (hc.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)).symm

private theorem reverse_connector_monodromy {x y : OrbitSurface Γ}
    (α : Path.Homotopic.Quotient x y) (e : OrbitSurface.projection Γ ⁻¹' {x})
    {γ : Path.Homotopic.Quotient y y} {a : Γ}
    (hγ : let hp := Loops.projection_isQuotientCoveringMap Γ
      let v := hp.isCoveringMap.monodromy α e
      hp.isCoveringMap.monodromy γ v = hp.toPermFiber y a v) :
    let hp := Loops.projection_isQuotientCoveringMap Γ
    hp.isCoveringMap.monodromy (α.trans (γ.trans α.symm)) e = hp.toPermFiber x a e := by
  let hp := Loops.projection_isQuotientCoveringMap Γ
  let cov := hp.isCoveringMap
  change cov.monodromy (α.trans (γ.trans α.symm)) e = _
  have hBack : cov.monodromy α.symm (cov.monodromy α e) = e := by
    rw [← cov.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,cov.monodromy_refl]
    rfl
  rw [cov.monodromy_trans_apply,cov.monodromy_trans_apply,hγ,hp.monodromy_toPermFiber,hBack]

private theorem chart_loop_through_cyclic (c : ParabolicCuspClass Γ)
    {y : OrbitSurface Γ} (γ : Path y y)
    (hγ : ∀ t, γ t ∈ range (classDiskMap Γ fillCut fillCut_pos c)) :
    ∃ (v : PuncturedDisk fillRadius) (p : Path v v)
      (hy : classDiskMap Γ fillCut fillCut_pos c v = y),
      γ = (p.map (classDiskMap Γ fillCut fillCut_pos c).continuous).cast hy.symm hy.symm := by
  let f := classDiskMap Γ fillCut fillCut_pos c
  let hf := (classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).isEmbedding
  let F := hf.toHomeomorph
  have hR (t : unitInterval) : γ t ∈ range f := hγ t
  let g : C(unitInterval,PuncturedDisk fillRadius) :=
    ⟨fun t => F.symm ⟨γ t,hR t⟩,F.symm.continuous.comp (γ.continuous.subtype_mk hR)⟩
  have hg (t : unitInterval) : f (g t) = γ t :=
    congrArg Subtype.val (F.apply_symm_apply ⟨γ t,hR t⟩)
  let v := g 0
  have hv : g 1 = v := hf.injective (by rw [hg,hg,γ.target,γ.source])
  let p : Path v v := ⟨g,rfl,hv⟩
  have hy : f v = y := (hg 0).trans γ.source
  refine ⟨v,p,hy,?_⟩
  ext t
  exact (hg t).symm

/-- A based loop brought by a connector into a genuine cusp chart has
actual deck monodromy conjugate to an integer power of that cusp's primitive. -/
theorem original_full_cusp_chart_loop_monodromy (c : ParabolicCuspClass Γ)
    {x y : OrbitSurface Γ} (e : OrbitSurface.projection Γ ⁻¹' {x})
    (α : Path x y) (γ : Path y y) (hγ : ∀ t, γ t ∈ cuspClassRegionAt Γ fillCut c) :
    ∃ (b : Γ) (n : ℤ),
      ((Loops.projection_isQuotientCoveringMap Γ).fundamentalGroupToMulOpposite
        e (FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧)).unop =
        b * (cuspClassPrimitive Γ c).val ^ n * b⁻¹ := by
  have hγ' (t : unitInterval) : γ t ∈ range (classDiskMap Γ fillCut fillCut_pos c) := by
    rw [range_classDiskMap]
    exact hγ t
  obtain ⟨v,p,hy,hγeq⟩ := chart_loop_through_cyclic Γ c γ hγ'
  subst y
  have heγ : γ = p.map (classDiskMap Γ fillCut fillCut_pos c).continuous := by
    simpa only [Path.cast_rfl_rfl] using hγeq
  subst γ
  let δ := (cuspClassPrimitive Γ c).val
  let K := Subgroup.zpowers (δ : SL(2,ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr δ.property
  letI : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  letI : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  let f := SubgroupLoops.inclusion K Γ hK
  let E := originalCuspCyclicChart Γ c
  let w := E v
  obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective K w
  let ec : OrbitSurface.projection K ⁻¹' {w} := ⟨z,hz⟩
  let γc : Path.Homotopic.Quotient w w := .mk (p.map E.continuous)
  let hc := Loops.projection_isQuotientCoveringMap K
  let hp := Loops.projection_isQuotientCoveringMap Γ
  let ec' : OrbitSurface.projection Γ ⁻¹' {f w} := ⟨z,congrArg f hz⟩
  let a := (hc.fundamentalGroupToMulOpposite ec γc).unop
  have ha : (a : SL(2,ℝ)) ∈ Subgroup.zpowers (δ : SL(2,ℝ)) := a.property
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hAn : (⟨a.val,hK a.property⟩ : Γ) = δ ^ n := Subtype.ext hn.symm
  have hm := monodromy_subgroup_at_same_lift Γ K hK ec γc
  change hp.isCoveringMap.monodromy (γc.map f) ec' =
    hp.toPermFiber (f w) (⟨a.val,hK a.property⟩ : Γ) ec' at hm
  rw [hAn] at hm
  let αq : Path.Homotopic.Quotient x (f w) := .mk α
  let ey := hp.isCoveringMap.monodromy αq e
  obtain ⟨b,hb⟩ := hp.exists_toPermFiber_eq ec' ey
  have hTransport : hp.isCoveringMap.monodromy (γc.map f) ey =
      hp.toPermFiber (f w) (b * δ ^ n * b⁻¹) ey := by
    rw [← hb,hp.monodromy_toPermFiber,hm]
    apply Subtype.ext
    change b • (δ ^ n • ec'.val) = (b * δ ^ n * b⁻¹) • (b • ec'.val)
    simp only [mul_smul,inv_smul_smul]
  have hBase := reverse_connector_monodromy Γ αq e hTransport
  refine ⟨b,n,?_⟩
  have hDeck : hp.fundamentalGroupToMulOpposite e (αq.trans ((γc.map f).trans αq.symm)) =
      MulOpposite.op (b * δ ^ n * b⁻¹) :=
    hp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr (congrArg Subtype.val hBase).symm
  have hMap : γc.map f = .mk (p.map (classDiskMap Γ fillCut fillCut_pos c).continuous) := by
    change Path.Homotopic.Quotient.mk ((p.map E.continuous).map f.continuous) = _
    congr 1
  have hDA := congrArg MulOpposite.unop hDeck
  rw [hMap] at hDA
  exact hDA

/-- Restrict the same actual monodromy to the smaller center chart. -/
theorem original_cusp_loop_monodromy (c : ParabolicCuspClass Γ)
    {x y : OrbitSurface Γ} (e : OrbitSurface.projection Γ ⁻¹' {x})
    (α : Path x y) (γ : Path y y) (hγ : ∀ t, γ t ∈ originalSmallCusp Γ c) :
    ∃ (b : Γ) (n : ℤ),
      ((Loops.projection_isQuotientCoveringMap Γ).fundamentalGroupToMulOpposite
        e (FundamentalGroup.fromPath ⟦α.trans (γ.trans α.symm)⟧)).unop =
        b * (cuspClassPrimitive Γ c).val ^ n * b⁻¹ := by
  refine original_full_cusp_chart_loop_monodromy Γ c e α γ (fun t => ?_)
  rw [← range_classDiskMap Γ fillCut fillCut_pos c]
  obtain ⟨w, _, hw⟩ := hγ t
  exact ⟨w, hw⟩

#print axioms original_cusp_loop_monodromy

end WP.V5.Local.BorderedWP.TraceCoordinates
