import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskLift

/-! Closing a lifted proper arc with its lifted waist subarc gives an
actual compact disk in the finite cut once the projected arcs meet only
at their two endpoints. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set unitInterval
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

private theorem path_trans_injectiveOn_half_open {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (q : Path y x) (hp : Function.Injective p) (hq : Function.Injective q)
    (hcross : range p ∩ range q ⊆ {x, y}) :
    InjOn (p.trans q) (Ico (0 : unitInterval) 1) := by
  have hno {a b : unitInterval} (hb₀ : 0 < (b : ℝ)) (hb₁ : (b : ℝ) < 1)
      (he : p a = q b) : False := by
    have h : q b ∈ ({x, y} : Set X) :=
      hcross ⟨⟨a, he⟩, mem_range_self b⟩
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h
    · have hb : b = 1 := hq (h.trans q.target.symm)
      exact hb₁.ne (by simpa using congrArg Subtype.val hb)
    · have hb : b = 0 := hq (h.trans q.source.symm)
      exact hb₀.ne' (by simpa using congrArg Subtype.val hb)
  intro a ha b hb h
  have ha₁ : (a : ℝ) < 1 := ha.2
  have hb₁ : (b : ℝ) < 1 := hb.2
  simp only [Path.trans_apply] at h
  split_ifs at h with ha' hb'
  · have huv := congrArg Subtype.val (hp h)
    exact Subtype.ext (by dsimp at huv; linarith)
  · exact (hno (by dsimp; linarith) (by dsimp; linarith) h).elim
  · exact (hno (by dsimp; linarith) (by dsimp; linarith) h.symm).elim
  · have huv := congrArg Subtype.val (hq h)
    exact Subtype.ext (by dsimp at huv; linarith)

/-- A proper arc and its chosen waist arc with the same lifted endpoints
bound a disk in the actual finite cut. The projected arcs must each
embed and meet only at their common endpoints. The interior region is
constructed by the registered ordinary Jordan theorem, then lifted and
shown to stay in the convex cut. -/
theorem finiteCut_two_arc_regularClosed_disk_lift
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ FiniteCut.cutOpen Δ F)
    {x y : ℍ} (p : Path x y) (q : Path y x)
    (hpc : range p ⊆ FiniteCut.pieceDomain Δ F z)
    (hqc : range q ⊆ FiniteCut.pieceDomain Δ F z)
    (hp : Function.Injective (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ∘ p))
    (hq : Function.Injective (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ∘ q))
    (hcross : let π := OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)
      (π '' range p) ∩ (π '' range q) ⊆ {π x, π y}) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ FiniteCut.pieceDomain Δ F z ∧
      InjOn (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)) K ∧
      (let π := OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)
       π '' frontier K = (π '' range p) ∪ (π '' range q)) ∧ closure (interior K) = K := by
  let Γ := FiniteCut.pieceGroup Δ F z
  let π := OrbitSurface.projection Γ
  let hπ := OrbitSurface.continuous_projection Γ
  let g : C(unitInterval, ℍ) := (p.trans q).toContinuousMap
  have hg : g 1 = ((1 : Γ) : SL(2, ℝ)) • g 0 := by
    change (p.trans q) 1 = ((1 : Γ) : SL(2, ℝ)) • (p.trans q) 0
    rw [Path.target, Path.source]
    exact (one_smul (SL(2, ℝ)) x).symm
  let f := SubgroupLoops.projectedLoop Γ g 1 hg
  have hfTrace : f.trace = (π '' range p) ∪ (π '' range q) := by
    change range (π ∘ ⇑(p.trans q)) = _
    rw [Set.range_comp, Path.trans_range, Set.image_union]
  have hfNull : basedClass f = 1 := by
    let e := Loops.fundamentalGroupEquiv Γ (g 0)
    exact e.injective ((FreeLoops.basedClass_projectedLoop Γ g 1 hg).trans
      (MulOpposite.op_one.trans e.map_one.symm))
  have hfSimple : f.Simple := by
    intro s hs t ht he
    have he' : ((p.trans q).map hπ) s = ((p.trans q).map hπ) t := he
    rw [Path.map_trans] at he'
    apply path_trans_injectiveOn_half_open (p.map hπ) (q.map hπ) hp hq ?_ hs ht he'
    simpa only [Path.map_coe, Set.range_comp] using hcross
  have hfSub : f.trace ⊆ imageDomain Γ (FiniteCut.pieceDomain Δ F z) := by
    rw [hfTrace]
    exact union_subset (image_mono hpc) (image_mono hqc)
  obtain ⟨K, hK, hKC, hI, hfrontier, hReg⟩ :=
    finiteCut_exists_null_loop_regularClosed_disk_lift Δ F z hz f hfSimple hfNull hfSub
  exact ⟨K, hK, hKC, hI, hfrontier.trans hfTrace, hReg⟩

theorem finiteCut_two_arc_disk_lift
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ FiniteCut.cutOpen Δ F)
    {x y : ℍ} (p : Path x y) (q : Path y x)
    (hpc : range p ⊆ FiniteCut.pieceDomain Δ F z)
    (hqc : range q ⊆ FiniteCut.pieceDomain Δ F z)
    (hp : Function.Injective (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ∘ p))
    (hq : Function.Injective (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ∘ q))
    (hcross : let π := OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)
      (π '' range p) ∩ (π '' range q) ⊆ {π x, π y}) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ FiniteCut.pieceDomain Δ F z ∧
      InjOn (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)) K ∧
      (let π := OrbitSurface.projection (FiniteCut.pieceGroup Δ F z)
       π '' frontier K = (π '' range p) ∪ (π '' range q)) := by
  obtain ⟨K, hK, hKC, hI, hFront, _⟩ :=
    finiteCut_two_arc_regularClosed_disk_lift Δ F z hz p q hpc hqc hp hq hcross
  exact ⟨K, hK, hKC, hI, hFront⟩

end WP.Spectral.RelativeGeodesic
