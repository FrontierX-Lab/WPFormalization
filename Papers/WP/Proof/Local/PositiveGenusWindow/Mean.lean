import Papers.WP.Proof.Local.PositiveGenusWindow.Classes
import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Parameters

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.PositiveGenusWindow
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.CarrierCut WP.V5.Stage1.LeadingLimit

/-- Positive finite source density supplies EVERY normal regime condition
of the true nonleading theorem. The bound is before ALL physical edge boxes;
no saddle compactness, cusp growth or limiting count is an extra assumption. -/
theorem actual_positive_genus_count_eventually_bounded
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hU : U.card=1)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q→ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (hpos : 0<∑i∈U,h i) (L0 : ℝ) (hL0 : 0≤L0)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    ∃B : ℝ,0≤B ∧∀ᶠm : ℕ in atTop,
      ∀I : Fin r→Set ℝ,(∀f,MeasurableSet (I f))→(∀f,I f⊆Icc (0:ℝ) L0)→
        (∫⁻X,subsetStatistic T S U h (rootedClassSet T S U h d) (pantsWindowTest I) X
          ∂wpProbability G (gs m) (ns m))≤ENNReal.ofReal B := by
  obtain ⟨a,b,ha,hb,hCompact⟩:=actual_parent_eventual_compact gs ns hg lam hlam hd
  obtain ⟨C,M,hC,_hM,g0,hBound⟩:=actual_positive_genus_box_expectation_bound
    P G H T MI S hS U hU hCover h d hRoot hpos L0 hL0 a b (lam+1) ha hb (by positivity)
  obtain ⟨K,hK⟩:=exists_nat_ge (M+2)
  have hn:=cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  have hRatio:= (tendsto_order.mp hd).2 (lam+1) (by linarith)
  let B:=C*(L0^2/2)^(carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)
  refine ⟨B,by dsimp only [B];positivity,?_⟩
  filter_upwards [hCompact,hRatio,hg.eventually_ge_atTop (max g0 (max 1 K)),
    hn.eventually_ge_atTop (max (∑i∈U,d i) (K+1))] with m hm hratio hgm hnm
  have hg0 : g0≤gs m:=le_trans (le_max_left _ _) hgm
  have hg1 : 1≤gs m:=by omega
  have hkg : K≤gs m:=by omega
  have hkn : K≤ns m-1:=by omega
  have hGR : (K:ℝ)≤gs m:=by exact_mod_cast hkg
  have hNR : (K:ℝ)≤((ns m-1:ℕ):ℝ):=by exact_mod_cast hkn
  have hsize : M≤ min (2*(gs m:ℝ)-1) ((ns m-1:ℕ):ℝ):=
    le_min (by linarith) (by linarith)
  have hgp : 0<(gs m:ℝ):=by exact_mod_cast (show 0<gs m by omega)
  have hng : (ns m:ℝ)≤(lam+1)*(gs m:ℝ):=(div_lt_iff₀ hgp).mp hratio |>.le
  intro I hI hbox
  exact hBound (gs m) (ns m) hg0 (by omega) hsize hng hm I hI hbox

end WP.V5.Local.PositiveGenusWindow
