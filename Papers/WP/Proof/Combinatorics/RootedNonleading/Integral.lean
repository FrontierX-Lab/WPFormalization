import Papers.WP.Proof.Combinatorics.RootedNonleading.Classes
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutIntegralBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.RootedNonleading
open Set MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedClasses WP.V5.Stage1.CarrierCut

/-- Full actual original nonleading root-class volume kernel integrated against the
ORIGINAL physical r-edge length/twist windows is O(g^(c-1)). All genus/cusp
classes are included, with constants before g,n and all windows in the box. -/
theorem actual_nonleading_classes_window_integral_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hc : U.card=1 ∨ U.card=2)
    (hCover : ∀ f : Fin r, S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q → ℕ) (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∃ g0 : ℕ, ∀ (g n : ℕ),
      g0≤g → (∑ i∈U, d i)≤n →
      M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) → (n : ℝ)≤N*(g : ℝ) →
      primitiveSaddleX g n∈Icc a b →
      ∀ (I : Fin r → Set ℝ), (∀ f, I f⊆Icc (0 : ℝ) L0) →
      (∫⁻ x : Fin r → ℝ in {x | ∀ f, 0≤x f}, pantsWindowTest I x*
        ENNReal.ofReal ((∑ o∈nonleadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n)*
          ∏ f, ENNReal.ofReal (x f))≤
      ENNReal.ofReal (C*(g : ℝ)^((U.card : ℤ)-1)*
        (L0^2/2)^(carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)) := by
  obtain ⟨C,M,hC,hM,g0,ht⟩ := actual_nonleading_classes_bound P G H T S hS U hc hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,g0,?_⟩
  intro g n hg ha0 hsize hng hsaddle I hI
  have hi := physical_window_lintegral_le_const
    (fun x => (∑ o∈nonleadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n)
    I L0 (C*(g : ℝ)^((U.card : ℤ)-1)) hL0
    (mul_nonneg hC.le (zpow_nonneg (Nat.cast_nonneg g) _)) hI (by
      intro x hx
      exact (ht g n hg ha0 hsize hng hsaddle x hx).2)
  conv_rhs => rw [←actual_edge_count S.emptyCuspData U hCover]
  exact hi

end WP.V5.Stage1.RootedNonleading
