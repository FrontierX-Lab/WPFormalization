import Papers.WP.Proof.Local.TwoRootIndependentKernel.Outside

/-! Literal source genus/cusp index transport through the SAME whole
matching. Original cusp labels are preserved individually before counting. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.Stage1.TwoRootSplitFunctor WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.SourceSlotRealization WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair

/-- Every original cusp index is transported by the already proved
identity-on-index root equivalence; this is not only a total cusp budget. -/
theorem cusp_count_isomorphism {n r : ℕ} (D E : MulticurveCutData n r)
    (I : D.Isomorphism E) (c : Fin D.components) :
    cuspCount D c=cuspCount E (I.vertexEquiv c):=by
  simpa only [cuspCount,Fintype.card_subtype] using
    Fintype.card_congr (rootCuspEquiv I (show I.vertexEquiv c=I.vertexEquiv c from rfl))

/-- Source-index congruence changes no actual family, measure, test or
slot vector. Both stability and positivity proofs are proof-irrelevant. -/
theorem source_integral_congr_indices {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)
    (h a h' a' k : ℕ) (hg : h=h') (ha : a=a')
    (st : WP.Stable h (a+k)) (st' : WP.Stable h' (a'+k))
    (x y : PositiveLengths k) (hxy : x.val=y.val)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    sourceWPIntegral F h a k st x.val x.property R hR j hj f=
      sourceWPIntegral F h' a' k st' y.val y.property R hR j hj f:=by
  cases hg
  cases ha
  have he : x=y:=Subtype.ext hxy
  cases he
  rfl

/-- The complete allocation change retains its ONE original physical
edge ordering literally. No independently sampled root coordinates occur. -/
theorem complete_allocation_edge {n r k1 k2 : ℕ} (D : MulticurveCutData n r)
    (c d : Fin D.components) (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p) :
    (completeAllocationMatchingEquiv D c d p M).2.1=M.2.2.1:=by
  rcases M with ⟨gen,sigma,e,col,I,h0,h1,hg,hc⟩
  rfl

end WP.V5.Stage1.JointPositiveKernel
