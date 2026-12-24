import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixGluing.RawCost

/-! Actual finite completions of the surviving pi/2 child. All root data
and all other finite children stay literal; no source law is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarFiniteCompletion
open Common VertexRoot FirstCut HeadBlob FiniteChainCompletion StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry CyclicReroot ComponentPruning

/-- Incoming root type can be changed only with its TRUE strict inequality;
all original descendant cells stay unchanged. -/
lemma packed_root_type (theta : ℝ) (ab : ℝ×ℝ) (l r : AngleTree)
    (h : StrictAdmissible 0 (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2)
    (htheta : 0≤theta ∧ theta<Real.pi) (hab : theta<ab.1+ab.2) :
    StrictAdmissible theta (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2 := by
  change StrictAdmissible theta (.node () (packAngleTree l).1 (packAngleTree r).1)
    ((WP.V5.BC.splitBranch (packAngleTree l).1 (packAngleTree r).1).symm
      (ab,(packAngleTree l).2,(packAngleTree r).2))
  change StrictAdmissible 0 (.node () (packAngleTree l).1 (packAngleTree r).1)
    ((WP.V5.BC.splitBranch (packAngleTree l).1 (packAngleTree r).1).symm
      (ab,(packAngleTree l).2,(packAngleTree r).2)) at h
  simp only [StrictAdmissible,packed_first,packed_left,packed_right] at h ⊢
  exact ⟨htheta.1,htheta.2,h.2.2.1,h.2.2.2.1,hab,h.2.2.2.2.2⟩

theorem actual_half_completion_strict (v : Spine (Real.pi/2)) (h : ℕ) :
    StrictAdmissible (Real.pi/2) (completion (halfSpineGeometry v) h).1
      (completion (halfSpineGeometry v) h).2 := by
  cases h with
  | zero => exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  | succ h =>
    let w := halfSpineGeometry v
    have hs := actual_completion_strict w (h+1)
    change StrictAdmissible 0
      (packAngleTree (graftPrefix (h+1) (stepWindow w 0 (h+1)) .nil)).1
      (packAngleTree (graftPrefix (h+1) (stepWindow w 0 (h+1)) .nil)).2 at hs
    change StrictAdmissible (Real.pi/2)
      (packAngleTree (graftPrefix (h+1) (stepWindow w 0 (h+1)) .nil)).1
      (packAngleTree (graftPrefix (h+1) (stepWindow w 0 (h+1)) .nil)).2
    have he : stepWindow w 0 (h+1) 0=v.val 0 := by simp [stepWindow,w,halfSpineGeometry]
    cases hb : (v.val 0).1
    · have ht : graftPrefix (h+1) (stepWindow w 0 (h+1)) .nil=
          .node (finiteType (v.val 0),continuationType (v.val 0))
            (decode (sideTree (v.val 0)).1 (sideTree (v.val 0)).2)
            (graftPrefix h (fun i => stepWindow w 0 (h+1) i.succ) .nil) := by
        rw [graftPrefix_succ,he]
        simp [spineAngles,hb]
      rw [ht] at hs ⊢
      apply packed_root_type (Real.pi/2) _ _ _ hs ⟨by positivity,by linarith [Real.pi_pos]⟩
      exact (v.property 0).2.2.1
    · have ht : graftPrefix (h+1) (stepWindow w 0 (h+1)) .nil=
          .node (continuationType (v.val 0),finiteType (v.val 0))
            (graftPrefix h (fun i => stepWindow w 0 (h+1) i.succ) .nil)
            (decode (sideTree (v.val 0)).1 (sideTree (v.val 0)).2) := by
        rw [graftPrefix_succ,he]
        simp [spineAngles,hb]
      rw [ht] at hs ⊢
      apply packed_root_type (Real.pi/2) _ _ _ hs ⟨by positivity,by linarith [Real.pi_pos]⟩
      have hh := (v.property 0).2.2.1
      change Real.pi/2<finiteType (v.val 0)+continuationType (v.val 0) at hh
      linarith

def vertexDepth (g : GraftedData) : GraftVertex g → ℕ :=
  Sum.elim (fun _ => 0) (fun v => (v.2.val.val.map List.length).getD 0)

lemma vertexDepth_childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code)
    (hc : g.children j=c) (u : RealChildVertex c) :
    vertexDepth g (childIn g j c hc u)=(u.val.val.map List.length).getD 0 := by cases hc;rfl

lemma actual_depth_excludes_active_tail (d : InfiniteStarSeed) (h : ℕ)
    (u : GraftVertex (infiniteGraftedData d))
    (hu : vertexDepth (infiniteGraftedData d) u<h) :
    ¬ActiveBelow d (infiniteChildCode d.2.2.2.2)
      (spinePath (halfSpineGeometry d.2.2.2.2) h) u := by
  rintro ⟨a,ha,p,hp,hpre⟩
  rw [ha] at hu
  erw [vertexDepth_childIn] at hu
  simp only [hp,Option.map_some,Option.getD_some] at hu
  have hlen := hpre.length_le
  rw [spinePath_length] at hlen
  omega

end WP.V5.Brownian.BC.StarFiniteCompletion
