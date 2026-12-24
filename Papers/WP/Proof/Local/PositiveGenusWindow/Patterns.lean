import Papers.WP.Proof.Local.PositiveGenusWindow.Area
import Papers.WP.Proof.Local.GlobalPatternAllocation.CuspLabels
import Papers.WP.Proof.Local.SlotPatternQuotient.Finite

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.PositiveGenusWindow
open WP.External WP.Critical WP.RandomGeometry WP.V5.Local
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.CarrierCut
open WP.V5.Local.ParabolicMean WP.V5.SourceSlotRealization WP.V5.GlobalAllocation
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- The literal complete ordered rooted-class count for one actual source
slot pattern, with every physical edge in the fixed closed length box. -/
def patternBoxCount (T : MulticurveTopology.{u,v,w,z} G H) {k : ℕ} (p : SlotPattern k)
    (h a : ℕ) (L0 : ℝ) {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  subsetStatistic T (skeleton p) {root p} (fun _=>h)
    (rootedClassSet T (skeleton p) {root p} (fun _=>h) (fun _=>a))
    (pantsWindowTest (fun _=>Icc (0:ℝ) L0)) X

theorem measurable_patternBoxCount (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {k : ℕ} (p : SlotPattern k)
    (h a : ℕ) (L0 : ℝ) (g n : ℕ) :
    Measurable (patternBoxCount T p h a L0 (g:=g) (n:=n)) :=
  subsetStatistic_measurable T (skeleton p) {root p} (fun _=>h)
    (rootedClassSet T (skeleton p) {root p} (fun _=>h) (fun _=>a)) MI _
    (pantsWindowTest_measurable _ (fun _=>measurableSet_Icc))

/-- Every fixed positive-genus original source pattern has vanishing
physical-area-normalized complete count mean in the true finite-density regime. -/
theorem positive_pattern_normalized_count_tendsto
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    {k : ℕ} (p : SlotPattern k) (h a : ℕ) (hpos : 0<h) (hst : Stable h (a+k))
    (L0 : ℝ) (hL0 : 0≤L0) (gs ns : ℕ→ℕ)
    (hs : ∀m,Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,patternBoxCount T p h a L0 X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  have hCover (e : Fin (Fintype.card p.Edge)) :
      (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
        (skeleton p).edgeVertex (e,1)∈({root p}:Finset _) := by
    left
    change vertexLab p (rawVertex p ((edgeLab p).symm e,0))∈({root p}:Finset _)
    rw [rawVertex_zero]
    exact Finset.mem_singleton_self _
  have hRoot : ∀i∈({root p}:Finset _),Stable ((fun _=>h) i)
      ((skeleton p).degree i+(fun _=>a) i) := by
    intro i hi
    have he : i=root p:=Finset.mem_singleton.mp hi
    subst i
    simpa only [source_root_degree,Nat.add_comm] using hst
  have hp : 0<∑i∈({root p}:Finset _),(fun _=>h) i := by simpa only [Finset.sum_singleton] using hpos
  obtain ⟨_hFinite,hSmall⟩:=actual_positive_genus_area_normalized_expectation
    P G H T MI (skeleton p) (skeleton_connected p) {root p} (by simp) hCover
    (fun _=>h) (fun _=>a) hRoot hp L0 hL0 gs ns hs hg lam hlam hd
  apply ENNReal.tendsto_nhds_zero.mpr
  intro eps heps
  by_cases htop : eps=∞
  · subst eps
    exact Eventually.of_forall (fun _=>le_top)
  · have hr : 0<eps.toReal:=ENNReal.toReal_pos heps.ne' htop
    filter_upwards [hSmall eps.toReal hr] with m hm
    have he:=hm (fun _=>Icc (0:ℝ) L0) (fun _=>measurableSet_Icc) (fun _=>Subset.rfl)
    simpa only [ENNReal.ofReal_toReal htop,patternBoxCount] using he

end WP.V5.Local.PositiveGenusWindow
