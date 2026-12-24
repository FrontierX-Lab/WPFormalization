import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningArcDiskExclusion
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer

/-! A returning spine has two noncommuting actual deck loops. In
particular, the whole spine cannot lie in a region with cyclic monodromy. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial
open WP.V5.Stage1.CyclicFaces
open WP.External.ShortLoopStraighteningGeometry
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

/-- The two loops are based at the actual original return point. The old
waist generator preserves its initial axis lift, while the return and
its closure along the waist end on a different lift. -/
theorem moving_edge_returning_spine_deck_group_not_isCyclic
    (c : Classes.Primitive Γ) (hs : InjOn (π ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : π (a 0) ∈ Classes.trace Γ c) (h₁ : π (a ℓ) ∈ Classes.trace Γ c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ c)
    (U : Set (OrbitSurface Γ))
    (hU : Classes.trace Γ c ∪ (π ∘ a) '' Icc 0 ℓ ⊆ U) :
    ¬ IsCyclic (subregionDeckGroup Γ U (a 0) (hU (Or.inl h₀))) := by
  let S := subregionDeckGroup Γ U (a 0) (hU (Or.inl h₀))
  let b := Classes.representative Γ c
  have hTraceStart := h₀
  obtain ⟨q,⟨t,ht⟩,hq⟩ := h₀
  have hPlane : π (b.axis t) = π (a 0) := by rwa [ht]
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (b.axis t) (a 0)).mp hPlane
  let u (r : ℝ) := δ • b.axis r
  let g₀ := (deckEquiv Γ).symm b.deck
  let g := δ*g₀*δ⁻¹
  have hu : Isometry u := (OrbitSurface.isometry_action Γ δ).comp b.isometry
  have hRaw (r : ℝ) : g₀ • b.axis r = b.axis (r+b.period) := by
    have h := b.translates r
    rw [show b.deck = deckEquiv Γ g₀ from ((deckEquiv Γ).apply_symm_apply b.deck).symm,
      deckEquiv_apply] at h
    exact h
  have hShift (r : ℝ) : g • u r = u (r+b.period) := by
    simp only [g,u,mul_smul,inv_smul_smul,hRaw]
  have hg : g ∈ S := by
    let P : Path (a 0) (g • a 0) :=
      { toFun := fun q => u (t+q.val*b.period)
        continuous_toFun := hu.continuous.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
        source' := by change u (t+0*b.period) = a 0; simpa only [zero_mul,add_zero] using hδ
        target' := by change u (t+1*b.period) = g • a 0; rw [one_mul,← hShift,show u t = a 0 from hδ] }
    apply (mem_subregionDeckGroup_iff_joinedIn Γ U (a 0) _ g).mpr
    refine ⟨P,fun r => hU (Or.inl ?_)⟩
    exact (projection_axisLift Γ c δ).subset ⟨P r,(mem_axisLift Γ c δ _).mpr ⟨_,rfl⟩,rfl⟩
  have hTr : IsPathConnected (Classes.trace Γ c) :=
    (isPathConnected_range b.isometry.continuous).image (OrbitSurface.continuous_projection Γ)
  have hJoin := hTr.joinedIn (π (a ℓ)) h₁ (π (a 0)) hTraceStart
  let p := hJoin.somePath
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let R := cov.liftPath p.toContinuousMap (a ℓ) p.source
  have hR : π ∘ R = p := cov.liftPath_lifts p.toContinuousMap (a ℓ) p.source
  have hStart : R 0 = a ℓ := cov.liftPath_zero p.toContinuousMap (a ℓ) p.source
  have hEnd : π (a 0) = π (R 1) := p.target.symm.trans (congrFun hR 1).symm
  obtain ⟨ε,hε⟩ := (OrbitSurface.projection_eq_iff Γ (a 0) (R 1)).mp hEnd
  have hεS : ε ∈ S := by
    let arc : Path (a 0) (a ℓ) :=
      { toFun := fun q => a (ℓ*q.val)
        continuous_toFun := ha.continuous.comp (continuous_const.mul continuous_subtype_val)
        source' := by simp
        target' := by simp }
    let ret : Path (a ℓ) (ε • a 0) := ⟨R,hStart,hε.symm⟩
    have hArcU (x : unitInterval) : π (arc x) ∈ U := by
      apply hU
      right
      exact ⟨ℓ*x.val,⟨mul_nonneg hℓ.le x.property.1,
        mul_le_of_le_one_right hℓ.le x.property.2⟩,rfl⟩
    have hRetU (x : unitInterval) : π (ret x) ∈ U := by
      apply hU
      left
      have he : π (R x) = p x := congrFun hR x
      change π (R x) ∈ Classes.trace Γ c
      rw [he]
      exact hJoin.somePath_mem x
    apply (mem_subregionDeckGroup_iff_joinedIn Γ U (a 0) _ ε).mpr
    refine ⟨arc.trans ret,fun x => ?_⟩
    change π ((arc.trans ret) x) ∈ U
    rw [Path.trans_apply]
    split_ifs
    · exact hArcU _
    · exact hRetU _
  intro hCyclic
  let : IsCyclic S := hCyclic
  let : CommGroup S := IsCyclic.commGroup
  have hComm : Commute ε g := congrArg Subtype.val (Commute.all (⟨ε,hεS⟩ : S) ⟨g,hg⟩).eq
  obtain ⟨s,hMove⟩ := PrimitiveRoots.exists_shift_of_commute Γ g ε u hu b.period b.period_pos hShift hComm
  have hEndOld : R 1 ∈ axisLift Γ c δ := by
    apply (mem_axisLift Γ c δ _).mpr
    refine ⟨t+s,?_⟩
    change u (t+s) = R 1
    rw [← hMove t,show u t = a 0 from hδ]
    exact hε
  have hUp : range R ⊆ upstairsCut Γ ({c} : Finset (Classes.Primitive Γ)) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨c,Finset.mem_singleton_self _,?_⟩
    have he : π (R x) = p x := congrFun hR x
    rw [he]
    exact hJoin.somePath_mem x
  obtain ⟨d,hd,δ',hLine⟩ := WP.V5.Local.AnnularHull.preconnected_cut_subset_line Γ {c}
    (fun v hv => (Finset.mem_singleton.mp hv).symm ▸ hs)
    (fun v hv w hw hne => (hne ((Finset.mem_singleton.mp hv).trans
      (Finset.mem_singleton.mp hw).symm)).elim)
    (range R) hUp (isPreconnected_range R.continuous) (range_nonempty _)
  rw [Finset.mem_singleton.mp hd] at hLine
  have hEqual := axisLift_eq_of_meet Γ c hs δ δ'
    ⟨R 1,hEndOld,hLine (mem_range_self 1)⟩
  have hBad : a ℓ ∈ axisLift Γ c δ := hEqual.symm ▸ (hStart ▸ hLine (mem_range_self 0))
  exact moving_edge_returning_endpoints_not_on_one_lift Γ c a ha ℓ hℓ hAway δ hBad
    ((mem_axisLift Γ c δ _).mpr ⟨t,hδ⟩)

/-- The actual returning spine cannot lie in a single embedded annular or
cusp collar region. This rules out a one-circle topology without choosing
which boundary walk traverses the arc. -/
theorem moving_edge_returning_spine_not_cylindrical
    (c : Classes.Primitive Γ) (hs : InjOn (π ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : π (a 0) ∈ Classes.trace Γ c) (h₁ : π (a ℓ) ∈ Classes.trace Γ c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ c)
    (U : Set (OrbitSurface Γ))
    (hU : Classes.trace Γ c ∪ (π ∘ a) '' Icc 0 ℓ ⊆ U)
    (T : Type*) [TopologicalSpace T] [ContractibleSpace T] :
    ¬ Nonempty ((LoopCircle × T) ≃ₜ U) := by
  rintro ⟨E⟩
  let x : U := ⟨π (a 0),hU (Or.inl h₀)⟩
  let : IsCyclic (FundamentalGroup U x) :=
    cyclic_fundamentalGroup_of_homotopyEquiv E.symm.toHomotopyEquiv
      cyclic_fundamentalGroup_circle_contractible x
  obtain ⟨g,hg⟩ := subregionDeckGroup_eq_zpowers_of_cyclic_pi1 Γ U (a 0) (hU (Or.inl h₀))
  apply moving_edge_returning_spine_deck_group_not_isCyclic Γ c hs a ha ℓ hℓ h₀ h₁ hAway U hU
  rw [hg]
  infer_instance

end WP.V5.Stage1.LeafNeighborhood
