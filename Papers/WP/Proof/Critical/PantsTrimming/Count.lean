import Papers.WP.Proof.Critical.DisjointPants.Complete
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
open scoped ENNReal Topology Classical
namespace WP.V5.Stage1.PantsTrimming
open Set MeasureTheory Filter WP.External WP.RandomGeometry
open WP.V5.Critical
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)

/-- A single ordered disjoint slot is exactly the ORIGINAL full physical
(0,L] pants count. Disjointness is vacuous; zero lengths never occur. -/
theorem windowCount_one_eq_pantsCount {g n:ℕ}(X:G.Moduli g n (fun _=>0))(L:ℝ) :
    DisjointPants.windowCount T X L (fun _:Fin 1=>Ioc 0 L)=H.pantsCount X L := by
  classical
  let e : {γ:DisjointPants.OrderedTuple T (r:=1) X L //
      ∀i,H.length (γ.val.val i)∈Ioc 0 L} ≃ H.OrderedPlanarTuple X 2 L 1 := {
    toFun γ:=γ.val.val
    invFun γ:=⟨⟨γ,fun i j hij=>(hij (Subsingleton.elim _ _)).elim⟩,fun i=>
      ⟨H.length_pos _,((H.mem_shortPlanar X 2 L _).mp (γ.property.2 i)).1⟩⟩
    left_inv γ:=Subtype.ext (Subtype.ext rfl)
    right_inv _:=rfl }
  change Nat.card {γ:DisjointPants.OrderedTuple T (r:=1) X L //
    ∀i,H.length (γ.val.val i)∈Ioc 0 L}=H.pantsCount X L
  rw [Nat.card_congr e,H.orderedPantsTuple_card,Nat.descFactorial_one]

/-- The actual count has no zero-length atom, including n=0. -/
theorem pantsCount_zero {g n:ℕ}(X:G.Moduli g n (fun _=>0)) : H.pantsCount X 0=0 := by
  classical
  change H.planarCount X 2 0=0
  rw [H.planarCount_eq_card]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  have hL:=((H.mem_shortPlanar X 2 0 γ).mp hγ).1
  exact (not_le_of_gt (H.length_pos γ)) hL

/-- Fewer than two actual original cusp labels gives the literal empty
pants catalogue, for every genus and physical cutoff (in particular n=0). -/
theorem pantsCount_zero_of_cusps_lt_two {g n:ℕ}(hn:n<2)
    (X:G.Moduli g n (fun _=>0))(L:ℝ) : H.pantsCount X L=0 := by
  change H.planarCount X 2 L=0
  rw [H.planarCount_eq_card]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  obtain ⟨_hL,U,_hU,hcard⟩:=(H.mem_shortPlanar X 2 L γ).mp hγ
  have hle:=Finset.card_le_univ U
  simp only [Fintype.card_fin] at hle
  omega

/-- Monotonicity of the original COMPLETE physical waist count. -/
theorem pantsCount_mono {g n:ℕ}(X:G.Moduli g n (fun _=>0)){L U:ℝ}(hLU:L≤U) :
    H.pantsCount X L≤H.pantsCount X U := by
  change H.planarCount X 2 L≤H.planarCount X 2 U
  rw [H.planarCount_eq_card,H.planarCount_eq_card]
  apply Finset.card_le_card
  intro γ hγ
  obtain ⟨hL,V,hV,hcard⟩:=(H.mem_shortPlanar X 2 L γ).mp hγ
  exact (H.mem_shortPlanar X 2 U γ).mpr ⟨hL.trans hLU,V,hV,hcard⟩

/-- Measurability is transported from the actual all-length MI count,
not introduced as a fresh counting-law premise. -/
theorem pantsCount_ennreal_measurable (MI:MirzakhaniIntegration G H T)
    {g n:ℕ}(hg:1≤g)(L:ℝ) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>(H.pantsCount X L:ℝ≥0∞)) := by
  have h:=DisjointPants.windowCount_measurable T MI (g:=g) (n:=n) hg (by decide:0<1) L
    (fun _:Fin 1=>Ioc 0 L) (fun _=>measurableSet_Ioc)
    (fun _ _ hx=>⟨hx.1.le,hx.2⟩)
  simpa only [windowCount_one_eq_pantsCount T] using h

theorem pantsCount_nat_measurable (MI:MirzakhaniIntegration G H T)
    {g n:ℕ}(hg:1≤g)(L:ℝ) : Measurable (fun X:G.Moduli g n (fun _=>0)=>H.pantsCount X L) := by
  exact (MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp
    (pantsCount_ennreal_measurable T MI hg L)

/-- Exact original physical first-mean limit, ALL c>=0 and cusp sequences,
with the source density c^2/(8*pi^2)*sinh(s/2), and no collar restriction. -/
theorem pantsCount_mean_tendsto (MI:MirzakhaniIntegration G H T)
    (n:ℕ→ℕ)(c:ℝ)(hc:0≤c)
    (hn:Tendsto (fun g:ℕ=>(n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (L:ℝ)(hL:0≤L) :
    Tendsto (fun g=>∫⁻X:G.Moduli g (n g) (fun _=>0),(H.pantsCount X L:ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop
      (𝓝 (ENNReal.ofReal (∫s in Ioc 0 L,c^2/(8*Real.pi^2)*Real.sinh (s/2)))) := by
  have h:=DisjointPants.all_critical_ordered_disjoint_moments T MI n c hc hn 1
    (fun _:Fin 1=>Ioc 0 L) (fun _=>measurableSet_Ioc) L hL
    (fun _ _ hx=>⟨hx.1.le,hx.2⟩)
  simpa only [windowCount_one_eq_pantsCount T,Fin.prod_univ_one] using h

end WP.V5.Stage1.PantsTrimming
