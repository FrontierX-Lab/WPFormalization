import Papers.WP.Proof.Tight.JointTightMarkedArc
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.DirectMetric

/-! The first shortest self-return of a nonembedded strict minimum gives
a genuine primitive simple geodesic. Its original deck preserves the cut chamber. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightReturn
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.ParabolicCut TightMarkedCaps

variable {Λ Δ : SurfaceGroup} (a : PSLAxis Λ)

theorem shortest (h : ¬Embedded a) :
    ∃ s t : ℝ, s < t ∧ t - s < a.period ∧
      projection Λ (a.axis s) = projection Λ (a.axis t) ∧
      InjOn (projection Λ ∘ a.axis) (Ico s t) := by
  let _ : T2Space (Representation.OrbitSurface Λ) := NativeQuotient.nativeOrbit_t2 Λ
  let K := Icc 0 a.period
  have hK : IsCompact K := isCompact_Icc
  let g := projection Λ ∘ a.axis
  have hg : Continuous g := (continuous_projection Λ).comp a.isometry.continuous
  obtain ⟨δ,hδ,hgap⟩ := compact_uniform_gap Λ _ (hK.image a.isometry.continuous)
  have gap (s t : ℝ) (hs : s ∈ K) (hlt : s < t) (he : g s = g t) : δ ≤ t - s := by
    obtain ⟨d,hd⟩ := (projection_eq_iff Λ _ _).mp he
    change (d : PSL2) • a.axis s = a.axis t at hd
    have hn : d ≠ 1 := by
      rintro rfl
      rw [Subgroup.coe_one,one_smul] at hd
      exact hlt.ne (a.isometry.injective hd)
    have hv := hgap (a.axis s) (mem_image_of_mem _ hs) d hn
    rw [hd,a.isometry.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr hlt)] at hv
    exact hv
  have first : ∃ s t : ℝ, s ∈ K ∧ t ∈ K ∧ s < t ∧ g s = g t ∧ t - s < a.period := by
    by_contra hn
    apply h
    have aux {s t} (hs : s ∈ Ico 0 a.period) (ht : t ∈ Ico 0 a.period) (hst : s < t)
        (he : g s = g t) : False :=
      hn ⟨s,t,Ico_subset_Icc_self hs,Ico_subset_Icc_self ht,hst,he,by linarith [hs.1,ht.2]⟩
    intro s hs t ht he
    exact le_antisymm (le_of_not_gt (fun h => aux ht hs h he.symm))
      (le_of_not_gt (fun h => aux hs ht h he))
  let S : Set (ℝ × ℝ) := (K ×ˢ K) ∩ {p | δ ≤ p.2 - p.1 ∧ g p.1 = g p.2}
  have hS : IsCompact S :=
    (hK.prod hK).inter_right ((isClosed_le continuous_const
      (continuous_snd.sub continuous_fst)).inter (isClosed_eq
        (hg.comp continuous_fst) (hg.comp continuous_snd)))
  obtain ⟨u,v,hu,hv,huv,he,hl⟩ := first
  have hm : (u,v) ∈ S := ⟨⟨hu,hv⟩,gap _ _ hu huv he,he⟩
  obtain ⟨⟨s,t⟩,⟨⟨hs,ht⟩,hd,hh⟩,hmin⟩ := hS.exists_isMinOn ⟨_,hm⟩
    (continuous_snd.sub continuous_fst).continuousOn
  refine ⟨s,t,sub_pos.mp (hδ.trans_le hd),lt_of_le_of_lt (hmin hm) hl,hh,?_⟩
  have aux {x y} (hx : x ∈ Ico s t) (hy : y ∈ Ico s t) (hlt : x < y)
      (he : g x = g y) : False := by
    have hk (z) (hz : z ∈ Ico s t) : z ∈ K := ⟨hs.1.trans hz.1,hz.2.le.trans ht.2⟩
    have hv : (x,y) ∈ S := ⟨⟨hk _ hx,hk _ hy⟩,gap _ _ (hk _ hx) hlt he,he⟩
    exact (not_lt.mpr (show t - s ≤ y - x from hmin hv)) (by linarith [hx.1,hy.2])
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt (fun h => aux hy hx h he.symm))
    (le_of_not_gt (fun h => aux hx hy h he))

theorem chamber {r : ℕ} (A : Fin r → PSLAxis Λ) (h : ¬(TightTurn.hits A a).Nonempty)
    (b : PSLAxis Λ) {s t : ℝ} (hb : (b.deck : PSL2) • a.axis s = a.axis t) :
    ∃ c : Vertex Λ A, b.deck • c = c := by
  have ha (u) : a.axis u ∈ CutTree.cutOpen Λ A :=
    by_contra (fun hn => h ⟨u,hn⟩)
  let z : CutTree.CutPoint Λ A := ⟨a.axis s,ha s⟩
  let c : Vertex Λ A := ConnectedComponents.mk z
  have hf : range a.axis ⊆ componentRegion Λ A c := by
    rw [componentRegion_eq_componentIn Λ A c z rfl]
    exact (isPreconnected_range a.isometry.continuous).subset_connectedComponentIn
      (mem_range_self s) (by rintro _ ⟨u,rfl⟩; exact ha u)
  have hmem : (b.deck : PSL2) • a.axis s ∈ componentRegion Λ A c :=
    hb.symm ▸ hf (mem_range_self t)
  exact ⟨c,component_fixed_of_point Λ A b.deck c z rfl hmem.choose_spec⟩

theorem no_hits {r : ℕ} (A : Fin r → PSLAxis Λ) (hA : IsSimpleCut Λ A)
    (hn : ∀ i, ¬pslConjugateOrInverse (A i).deck a.deck)
    (c : Vertex Λ A) (hc : a.deck • c = c) : ¬(TightTurn.hits A a).Nonempty := by
  intro h
  obtain ⟨v,W,d,s,t,hd,_,hne,_⟩ := TightTurn.backtrack A hA a hn ∅
    (by simp) h c ⟨1,Subgroup.one_mem _,(one_smul _ c).trans hc.symm⟩
  rw [Subgroup.normalClosure_empty,Subgroup.mem_bot] at hd
  exact hne (hd.symm ▸ TightShortArc.move_one A W)

theorem close {s t : ℝ} (hst : s < t)
    (hi : InjOn (projection Λ ∘ a.axis) (Ico s t))
    (d : Deck Λ) (hd : (d : PSL2) • a.axis s = a.axis t) (hax : IsAxial (d : PSL2)) :
    ∃ b : PSLAxis Λ, b.deck = d ∧ Embedded b := by
  let l := classicalLift (Deck Λ) Λ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Λ) Λ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Λ) Λ.property.2
  let γ := l.equivalence.symm d
  have hγ : l.equivalence γ = d := l.equivalence.apply_symm_apply _
  have hm : (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) = (d : PSL2) :=
    (l.projects γ).trans (congrArg Subtype.val hγ)
  have ht := (isAxial_mk_iff _).mp (hm.symm ▸ hax)
  let f (u : unitInterval) := s + u.val * (t - s)
  let F : C(unitInterval,ℍ) := ⟨fun u => a.axis (f u),a.isometry.continuous.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩
  have he : F 1 = (γ : SL(2, ℝ)) • F 0 := by
    rw [← lift_action,hγ]
    change a.axis (f 1) = (d : PSL2) • a.axis (f 0)
    rw [show f 1 = t by simp [f],show f 0 = s by simp [f],hd]
  let p := SubgroupLoops.projectedLoop l.group F γ he
  have hf : p.Simple := by
    intro u hu v hv huv
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group (F u) (F v)).mp huv
    have hq : projection Λ (F u) = projection Λ (F v) := by
      apply (projection_eq_iff Λ _ _).mpr
      refine ⟨l.equivalence g, ?_⟩
      change (l.equivalence g : PSL2) • F u = F v
      rw [lift_action]
      exact hg
    have mem (w : unitInterval) (hw : w ∈ Ico 0 1) : f w ∈ Ico s t := by
      have hpos := sub_pos.mpr hst
      exact ⟨le_add_of_nonneg_right (mul_nonneg w.property.1 hpos.le),
        by unfold f; linarith [mul_lt_of_lt_one_left hpos (show w.val < 1 from hw.2)]⟩
    have h' := hi (mem u hu) (mem v hv) hq
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr hst.ne') (add_left_cancel h'))
  have hp := primitive_of_simple_hyperbolic_lift l.group p hf F (fun _ => rfl) γ he ht
  have hi' := simple_hyperbolicAxis_injOn l.group p hf F (fun _ => rfl) γ he ht
  let b : PSLAxis Λ :=
    ⟨d,hyperbolicAxis γ ht,isometry_hyperbolicAxis γ ht,
      translationLength γ,translationLength_pos γ ht,
      fun t => by rw [← hγ, lift_action]; exact hyperbolicAxis_translates γ ht t, by
        intro e n hn hpow
        apply hp (l.equivalence.symm e) n hn
        rw [← map_pow, hpow]⟩
  refine ⟨b,rfl,?_⟩
  intro u hu v hv huv
  apply hi' hu hv
  obtain ⟨k,hk⟩ := (projection_eq_iff Λ _ _).mp huv
  apply (OrbitSurface.projection_eq_iff l.group _ _).mpr
  refine ⟨l.equivalence.symm k, ?_⟩
  change ((l.equivalence.symm k : l.group) : SL(2, ℝ)) • b.axis u = b.axis v
  rw [← lift_action, l.equivalence.apply_symm_apply]
  exact hk

end WP.V5.GenuineChildCut.TightReturn
end
