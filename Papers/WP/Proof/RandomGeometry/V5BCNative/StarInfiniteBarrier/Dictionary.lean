import Papers.WP.Proof.RandomGeometry.V5BCNative.StarAddressCompletion.Chains
import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.FiniteBarrier

/-! Exact cones and original addresses, across the SAME actual finite and
infinite grafts. No probability law or geometric realization is selected. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarInfiniteBarrier
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier StarPrefixGluing
open StarFiniteCompletion StarAddressCompletion PairedSideHeight FiniteChainCompletion
open WP.V5.Brownian.BC.Geometry

lemma portBelow_iff_address (g : GraftedData) (p : BlackPort g.patch) (a : List Bool)
    (v : GraftVertex g) :
    PortBelow g p a v ↔ ∃ b : List Bool, StarAddressCompletion.vertexAddress g v=Sum.inr (p,some b) ∧ a.IsPrefix b := by
  constructor
  · rintro ⟨u,rfl,b,hb,hpre⟩
    exact ⟨b,by simp only [StarAddressCompletion.vertexAddress,Sum.elim_inr,hb],hpre⟩
  · rintro ⟨b,hb,hpre⟩
    cases v with
    | inl i => cases hb
    | inr v =>
      obtain ⟨q,u⟩ := v
      have hh := Prod.mk.inj (Sum.inr.inj hb)
      obtain ⟨rfl,ha⟩ := hh
      exact ⟨u,rfl,b,ha,hpre⟩

lemma realChild_of_address (g : GraftedData) (p : BlackPort g.patch) (a : List Bool)
    (v : GraftVertex g) (hv : StarAddressCompletion.vertexAddress g v=Sum.inr (p,some a)) :
    ∃ u : RealChildVertex (g.children p), v=Sum.inr ⟨p,u⟩ ∧ u.val.val=some a := by
  cases v with
  | inl i => cases hv
  | inr v =>
    obtain ⟨q,u⟩ := v
    have hh := Prod.mk.inj (Sum.inr.inj hv)
    obtain ⟨rfl,ha⟩ := hh
    exact ⟨u,rfl,ha⟩

section Common
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

/-- Inverse of the actual tagged common-region equivalence, with original
child addresses and all root/other-child indices. -/
def intoFinite (v : GraftVertex (infiniteGraftedData d))
    (hv : ¬ActiveBelow d (infiniteChildCode d.2.2.2.2)
      (spinePath (halfSpineGeometry d.2.2.2.2) h) v) :
    GraftVertex (starData d (finiteChildCode t)) :=
  embed d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)
    ((carrierEquiv d t h T ht).symm
      ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2)
        (spinePath (halfSpineGeometry d.2.2.2.2) h)).symm ⟨v,hv⟩))

lemma actual_intoFinite_address (v : GraftVertex (infiniteGraftedData d)) (hv) :
    StarAddressCompletion.vertexAddress (starData d (finiteChildCode t)) (intoFinite d t h T ht v hv)=
      StarAddressCompletion.vertexAddress (infiniteGraftedData d) v := by
  unfold intoFinite
  rw [actual_common_address d t h T ht,Equiv.apply_symm_apply]
  exact congrArg (StarAddressCompletion.vertexAddress (infiniteGraftedData d))
    (congrArg Subtype.val ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2)
      (spinePath (halfSpineGeometry d.2.2.2.2) h)).apply_symm_apply ⟨v,hv⟩))

lemma actual_intoFinite_label (v : GraftVertex (infiniteGraftedData d)) (hv) :
    localChildLabel (starData d (finiteChildCode t)) (intoFinite d t h T ht v hv)=
      localChildLabel (infiniteGraftedData d) v := by
  unfold intoFinite
  rw [actual_common_label d t h T ht,Equiv.apply_symm_apply]
  exact congrArg (localChildLabel (infiniteGraftedData d))
    (congrArg Subtype.val ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2)
      (spinePath (halfSpineGeometry d.2.2.2.2) h)).apply_symm_apply ⟨v,hv⟩))

end Common
end WP.V5.Brownian.BC.StarInfiniteBarrier
