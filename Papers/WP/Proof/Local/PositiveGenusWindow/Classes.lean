import Papers.WP.Proof.Combinatorics.RootedNonleading.Expected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal
namespace WP.V5.Local.PositiveGenusWindow
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.CarrierCut

/-- Positive selected genus violates the FIRST original leading condition;
no topological conclusion about an independently chosen neighborhood is used. -/
theorem not_original_leading_of_positive_root_genus {r q : ℕ}
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q→ℕ)
    (hpos : 0<∑i∈U,h i) (a : Fin q→ℕ) : ¬OriginalLeading S U h a := by
  intro hLead
  exact (Nat.ne_of_gt hpos) hLead.1

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- ALL original rooted classes with positive selected genus are genuinely
nonleading, for every exterior allocation and original cusp labelling. -/
theorem positive_genus_nonleadingClassSet_eq
    (T : MulticurveTopology.{u,v,w,z} G H) {g n r q : ℕ}
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q→ℕ)
    (hpos : 0<∑i∈U,h i) :
    nonleadingClassSet T S U h d (g:=g) (n:=n)=rootedClassSet T S U h d := by
  unfold nonleadingClassSet
  apply Finset.filter_eq_self.mpr
  intro o _ho
  exact not_original_leading_of_positive_root_genus S U h hpos (selectedGenus T S U h o)

/-- A SINGLE positive-genus root has a true O(1) complete boxed-count mean,
with the same ordered physical edge/cusp conventions as scalar MI. -/
theorem actual_positive_genus_box_expectation_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hU : U.card=1)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q→ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (hpos : 0<∑i∈U,h i)
    (L0 : ℝ) (hL0 : 0≤L0) (a b N : ℝ) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃C M : ℝ,0<C ∧ 0<M ∧∃g0 : ℕ,∀g n : ℕ,
      g0≤g→(∑i∈U,d i)≤n→M≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ)→
      (n:ℝ)≤N*(g:ℝ)→primitiveSaddleX g n∈Icc a b→
      ∀I : Fin r→Set ℝ,(∀f,MeasurableSet (I f))→(∀f,I f⊆Icc (0:ℝ) L0)→
      (∫⁻X,subsetStatistic T S U h (rootedClassSet T S U h d) (pantsWindowTest I) X
        ∂wpProbability G g n)≤
        ENNReal.ofReal (C*(L0^2/2)^(
          carrierSlots S.emptyCuspData U-(S.emptyCuspData.internalEdges U).card)) := by
  obtain ⟨C,M,hC,hM,g0,hBound⟩:=actual_nonleading_window_expectation_bound
    P G H T MI S hS U (Or.inl hU) hCover h d hRoot L0 hL0 a b N ha hb hN
  refine ⟨C,M,hC,hM,g0,?_⟩
  intro g n hg hn hsize hng hx I hI hbox
  have he:=hBound g n hg hn hsize hng hx I hI hbox
  rw [positive_genus_nonleadingClassSet_eq T S U h d hpos] at he
  simpa only [hU,Nat.cast_one,sub_self,zpow_zero,mul_one] using he

end WP.V5.Local.PositiveGenusWindow
