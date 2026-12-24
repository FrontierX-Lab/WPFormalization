import Papers.WP.Proof.Local.TightPartialPath
import Papers.WP.Proof.Local.TightFillingKernel

/-! Partial cusp filling. The centres left out of the target remain protected. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.CuspDiskFamily

theorem path_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {V : Set Y} {B : X → Y} (hb : IsEmbedding B) (h : V ⊆ range B)
    (hp : IsPathConnected V) : IsPathConnected (B ⁻¹' V) := by
  let e := hb.homeomorphImage (B ⁻¹' V)
  have hq : IsPathConnected (B '' (B ⁻¹' V)) := by
    rw [image_preimage_eq_of_subset h]
    exact hp
  let _ := isPathConnected_iff_pathConnectedSpace.mp hq
  exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X : Type*} [TopologicalSpace X]
    (i : C(OrbitSurface Γ, X)) (B : C(X, FilledPoint Γ))
variable (hb : IsOpenEmbedding B) (he : ∀ z, B (i z) = oldPoint Γ z)

include hb he in
theorem chart_old (z : X) : B z ∈ range (oldPoint Γ) ↔ z ∈ range i := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,hb.injective ((he w).trans hw)⟩
  rintro ⟨w,rfl⟩
  exact ⟨w,(he w).symm⟩

include hb he in
theorem charts [Finite (ParabolicCuspClass Γ)] : (range i)ᶜ.Countable := by
  apply ((countable_range (newPoint Γ)).preimage hb.injective).mono
  intro z hz
  change B z ∈ range (newPoint Γ)
  have hx : B z ∉ range (oldPoint Γ) := fun h => hz ((chart_old Γ i B hb he z).mp h)
  cases ha : B z with
  | inl w => exact (hx ⟨w,ha.symm⟩).elim
  | inr c => exact ⟨c,rfl⟩

include hb he in
theorem partial_extend [Finite (ParabolicCuspClass Γ)]
    {G : Type*} [Group G] (x : OrbitSurface Γ) (f : FundamentalGroup (OrbitSurface Γ) x →* G)
    (hf : ∀ c, newPoint Γ c ∈ range B → Kills (oldInclusion Γ) f (disc Γ c)) :
    ∃ F : FundamentalGroup X (i x) →* G, ∀ a, F (FundamentalGroup.map i x a) = f a := by
  let _ : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let _ : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  let S := {c | newPoint Γ c ∈ range B}
  have hi : IsOpenEmbedding i := IsOpenEmbedding.of_comp i hb (by
    rw [show B ∘ i = oldPoint Γ from funext he]
    exact oldPoint_isOpenEmbedding Γ)
  have hs (c) (hc : c ∈ S) : disc Γ c ⊆ range B := by
    rintro (w|d) hd
    · exact ⟨i w,he w⟩
    have h : d = c := (newPoint_mem_center_range Γ d c).mp hd
    subst d
    exact hc
  refine (extend (Set.toFinite S) i hi x f (fun c => B ⁻¹' disc Γ c)
    (fun c _ => (centerChart_isOpenEmbedding Γ c).isOpen_range.preimage B.continuous)
    ?_ ?_ ?_ ?_ ?_).2
  · intro c hc
    let _ := filledCenterChart_contractible Γ c
    exact path_preimage hb.isEmbedding (hs c hc)
      (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
  · intro c hc
    have h : range i = B ⁻¹' range (oldPoint Γ) :=
      Set.ext fun z => (chart_old Γ i B hb he z).symm
    rw [h, ← preimage_inter]
    exact path_preimage hb.isEmbedding (inter_subset_right.trans (hs c hc))
      (connected_overlap Γ c)
  · intro c _ d _ h z hz
    apply (chart_old Γ i B hb he z).mp
    have he' : B z ∈ disc Γ c ∩ disc Γ d := hz
    cases hi' : B z with
    | inl w => exact ⟨w,rfl⟩
    | inr b =>
      rw [hi'] at he'
      exact (h (((newPoint_mem_center_range Γ b c).mp he'.1).symm.trans
        ((newPoint_mem_center_range Γ b d).mp he'.2))).elim
  · intro z
    rw [← chart_old Γ i B hb he z]
    cases hu : B z with
    | inl w => exact Or.inl ⟨w,rfl⟩
    | inr c =>
      refine Or.inr ⟨c,⟨z,hu⟩,?_⟩
      change B z ∈ disc Γ c
      rw [hu]
      exact (newPoint_mem_center_range Γ c c).mpr rfl
  intro c hc y p a ha
  apply hf c hc y p a
  intro t
  change oldPoint Γ (a t) ∈ disc Γ c
  rw [← he]
  exact ha t

end WP.V5.GenuineChildCut.TightFill

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open FundamentalGroup

variable (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (i : C(OrbitSurface Γ, OrbitSurface Δ)) (B : C(OrbitSurface Δ, FilledPoint Γ))
variable (hb : IsOpenEmbedding B) (he : ∀ z, B (i z) = oldPoint Γ z)
  (F : C(ℍ, ℍ)) (e : Γ →* Δ)
variable (hf : ∀ z, OrbitSurface.projection Δ (F z) = i (OrbitSurface.projection Γ z))
  (heq : ∀ a z, F (a • z) = e a • F z)

local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ

include hb he in
omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem open_source : IsOpenEmbedding i :=
  IsOpenEmbedding.of_comp i hb (by
    rw [show B ∘ i = oldPoint Γ from funext he]
    exact oldPoint_isOpenEmbedding Γ)

include hf heq in
theorem general_loop (z : ℍ) (d : Γ) :
    mapOfEq i (hf z).symm ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d)) =
      (Loops.fundamentalGroupEquiv Δ (F z)).symm (MulOpposite.op (e d)) := by
  let _ : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let a := PathConnectedSpace.somePath z (d • z)
  let b : Path (F z) (e d • F z) := (a.map F.continuous).cast rfl (heq d z).symm
  have ha : (Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d) =
      Loops.projectedLoopClass Γ d a := by
    apply (Loops.fundamentalGroupEquiv Γ z).injective
    rw [MulEquiv.apply_symm_apply, Loops.fundamentalGroupEquiv_projectedLoop]
  have hb : (Loops.fundamentalGroupEquiv Δ (F z)).symm (MulOpposite.op (e d)) =
      Loops.projectedLoopClass Δ (e d) b := by
    apply (Loops.fundamentalGroupEquiv Δ (F z)).injective
    rw [MulEquiv.apply_symm_apply, Loops.fundamentalGroupEquiv_projectedLoop]
  rw [ha, hb, mapOfEq_apply]
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext (funext fun t => (hf (a t)).symm)

include hb he hf heq in
theorem partial_quotient [Finite (ParabolicCuspClass Γ)] {G : Type*} [Group G] (φ : Γ →* G)
    (hφ : ∀ b : primitiveParabolics Γ,
      newPoint Γ (Quotient.mk (parabolicCuspSetoid Γ) b) ∈ range B → φ b.val = 1)
    (d : Γ) (hd : e d = 1) : φ d = 1 := by
  let z := UpperHalfPlane.I
  let f := φ.op.comp (Loops.fundamentalGroupEquiv Γ z).toMonoidHom
  have h (c) (hc : newPoint Γ c ∈ range B) :
      Kills (oldInclusion Γ) f (disc Γ c) := by
    obtain ⟨b,rfl⟩ := Quotient.exists_rep c
    intro y p a ha
    let r : π₀ ⁻¹' {π₀ z} := ⟨z, rfl⟩
    let v := (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk p).symm r
    change φ.op (Loops.fiberFundamentalGroupEquiv Γ r (shift p _)) = 1
    rw [moved]
    apply MulOpposite.unop_injective
    obtain ⟨k,n,h⟩ := local_power Γ v a b ha
    change φ (Loops.fiberFundamentalGroupEquiv Γ v (Path.Homotopic.Quotient.mk a)).unop = 1
    rw [h, map_mul, map_mul, map_inv, map_zpow, hφ b hc, one_zpow, mul_one, mul_inv_cancel]
  obtain ⟨H, hH⟩ := partial_extend Γ i B hb he _ f h
  have hq := general_loop Γ Δ i F e hf heq z d
  rw [hd, MulOpposite.op_one, map_one] at hq
  have ht {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (j : C(X, Y)) {x : X} {y : Y} (h : j x = y) (a : FundamentalGroup X x) :
      mapOfEq j h a = 1 ↔ map j x a = 1 := by
    subst y
    rw [mapOfEq_apply]
    induction a using Path.Homotopic.Quotient.ind with
    | _ a => rfl
  rw [ht] at hq
  have hs := hH ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d))
  rw [hq, map_one] at hs
  change 1 = φ.op ((Loops.fundamentalGroupEquiv Γ z) _) at hs
  rw [MulEquiv.apply_symm_apply] at hs
  exact congrArg MulOpposite.unop hs.symm

include he hf heq in
omit [DiscreteTopology Δ] in
theorem partial_fibre (z w : ℍ) (h : F z = F w) : ∃ a : Γ, e a = 1 ∧ a • z = w := by
  have hx : π₀ z = π₀ w := by
    apply (oldPoint_isOpenEmbedding Γ).injective
    rw [← he, ← he, ← hf, ← hf, h]
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hx
  refine ⟨a, ?_, ha⟩
  apply IsCancelSMul.right_cancel _ _ (F z)
  rw [← heq, ha, one_smul, h]

end WP.V5.GenuineChildCut.TightFill
