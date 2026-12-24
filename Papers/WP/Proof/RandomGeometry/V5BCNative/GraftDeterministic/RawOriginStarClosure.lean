import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.FiniteBallSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarInfiniteBarrier.Barrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCutoff.FiniteBarrier

/-! A uniform lower estimate for the actual developed origin sites at the
common root of finite completions gives the original infinite realization
via the literal chain transport and escaping spine labels. -/
noncomputable section
open Set Metric
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier StarPrefixGluing
open StarFiniteCompletion StarAddressCompletion PairedSideHeight FiniteChainCompletion
open StarInfiniteBarrier StarPrefixCutoff DecorationPath CanonicalGraftAtlas CyclicReroot
open WP.V5.Brownian.BC.Geometry GraftRealizationProposal

abbrev completionGraftedData (d : InfiniteStarSeed) (h : ℕ) :=
  starData d (finiteChildCode (completion (halfSpineGeometry d.2.2.2.2) h))

/-- The actual root test controlling every finite-completion origin site,
in the common root-patch scale and with one bound for all completions. -/
def UniformOriginSiteLowerBound (d : InfiniteStarSeed) (C : ℝ) : Prop :=
  ∀ h : ℕ, ∀ a : GraftOriginSite (completionGraftedData d h),
    C ≤ graftOriginSiteLog (completionGraftedData d h) a
      ((canonicalGraftAtlas (completionGraftedData d h)).chart (.inl d.2.1.2.1) •
        d.2.1.2.2.2.val)

private theorem child_parent_of_finite (c : Code) (t : FiniteTree) (hc : c = .inl t)
    (v : RealChildVertex c) (hv : v.val.val ≠ some []) :
    ∃ (b : List Bool) (k : Bool) (u : RealChildVertex c),
      u.val.val = some b ∧ v.val.val = some (b ++ [k]) := by
  subst c
  exact nonfirst_child_parent t v hv

theorem completion_child_eq (d : InfiniteStarSeed) (t : FiniteTree)
    (p : BlackPort d.1) :
    (starData d (finiteChildCode t)).children p = .inl ((finiteSeed d t).2.2 p) := by
  classical
  change childrenFamily d (finiteChildCode t) p = _
  by_cases hp : p = d.2.2.1 <;> simp only [childrenFamily,finiteSeed,hp,↓reduceDIte] <;> rfl

/-- The descendant metric barrier is transferred by literally completing
each original finite chain, retaining every triangle point and cost. -/
theorem graftInfiniteStar_barrier_of_uniform_origin (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d)) (C : ℝ)
    (hOrigin : UniformOriginSiteLowerBound d C)
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (hNonfirst : v.val.val ≠ some [])
    (y : GraftRawPoint (infiniteGraftedData d))
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1) :
    max 0 (C - Real.log (incomingLambda (patchCode (infiniteGraftedData d))
      (blackStub (infiniteGraftedData d) p) / Real.sqrt 2) -
      incomingLabel ((infiniteGraftedData d).children p) v.val / 2) ≤
      dist (graftedAreaRoot (infiniteGraftedData d) G)
        (graftProjection (infiniteGraftedData d) G y) := by
  classical
  let w := halfSpineGeometry d.2.2.2.2
  let a := v.val.val.getD []
  have hv : v.val.val=some a := RootForestEdges.real_child_address _ v
  have hvnil : some a ≠ some [] := fun h => hNonfirst (hv.trans h)
  let u : GraftVertex (infiniteGraftedData d) := Sum.inr ⟨p,v⟩
  let A := max 0 (C-Real.log (incomingLambda (patchCode (infiniteGraftedData d))
    (blackStub (infiniteGraftedData d) p) / Real.sqrt 2)-
    incomingLabel ((infiniteGraftedData d).children p) v.val/2)
  let x : GraftRawPoint (infiniteGraftedData d) := (Sum.inl d.2.1.2.1,d.2.1.2.2.2)
  let H := vertexDepth (infiniteGraftedData d) u+1
  have hAll (n : ℕ) (chain : Fin (n+1) → GraftRawPoint (infiniteGraftedData d))
      (h0 : chain 0=x) (hn : chain ⟨n,by omega⟩=y) :
      ENNReal.ofReal A≤∑ i : Fin n,graftedLinkCost (infiniteGraftedData d)
        (chain i.castSucc) (chain i.succ) := by
    obtain ⟨h,q,hH,_hStrict,hpoint,htag,_hLabels,_hLocal,_hout,hCost⟩ :=
      actual_infinite_star_addressed_chain_completion d H n chain
    let gf := starData d (finiteChildCode (completion w h))
    have hu : ¬ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath w h) u :=
      actual_depth_excludes_active_tail d h u (by dsimp only [H] at hH;omega)
    let uf : GraftVertex gf :=
      intoFinite d (completion w h) h .nil (actual_completion_decode w h) u hu
    have hat : StarAddressCompletion.vertexAddress gf uf=Sum.inr (p,some a) := by
      calc
        _ = StarAddressCompletion.vertexAddress (infiniteGraftedData d) u :=
          actual_intoFinite_address d (completion w h) h .nil (actual_completion_decode w h) u hu
        _ = _ := by simp only [u,StarAddressCompletion.vertexAddress,Sum.elim_inr,hv];rfl
    obtain ⟨vf,huf,hvf⟩ := realChild_of_address gf p a uf hat
    have hlabel : incomingLabel (gf.children p) vf.val=
        incomingLabel ((infiniteGraftedData d).children p) v.val := by
      have hh :=
        actual_intoFinite_label d (completion w h) h .nil (actual_completion_decode w h) u hu
      change localChildLabel gf uf=_ at hh
      rw [huf] at hh
      exact hh
    let Gf := graftMetricRegularity_of_patch gf hb.2.2
    have hP : ValidCode (patchCode gf) := strict_free _ _ _ hb.1
    have hC (j : BlackPort d.1) : ValidCode (gf.children j) := by
      rw [show gf.children j = _ from completion_child_eq d (completion w h) j]
      exact strict_free _ _ _ (actual_all_completion_children_strict d ho h j)
    have hq0 : q 0=(Sum.inl d.2.1.2.1,d.2.1.2.2.2) := by
      apply Prod.ext
      · apply vertexAddress_injective gf
        exact (htag 0).trans (congrArg (fun z : GraftRawPoint (infiniteGraftedData d) =>
          StarAddressCompletion.vertexAddress (infiniteGraftedData d) z.1) h0)
      · exact (hpoint 0).trans (congrArg Prod.snd h0)
    have hqy : PortBelow gf p a (q ⟨n,by omega⟩).1 := by
      obtain ⟨b,hb,hpre⟩ := (portBelow_iff_address (infiniteGraftedData d) p a y.1).mp hy
      apply (portBelow_iff_address gf p a _).mpr
      exact ⟨b,((htag ⟨n,by omega⟩).trans
        (congrArg (fun z : GraftRawPoint (infiniteGraftedData d) =>
          StarAddressCompletion.vertexAddress (infiniteGraftedData d) z.1) hn)).trans hb,hpre⟩
    have hbound : A≤dist (graftedAreaRoot gf Gf) (graftProjection gf Gf (q ⟨n,by omega⟩)) := by
      have hvn : vf.val.val ≠ some [] := by
        rw [hvf]
        exact hvnil
      have hLoop := graftOrigin_child_loop_barrier gf hP hC Gf C (hOrigin h) p vf
      let tf := (finiteSeed d (completion w h)).2.2 p
      have hcf : gf.children p = .inl tf := completion_child_eq d (completion w h) p
      obtain ⟨b,c,u,hu,hv⟩ := child_parent_of_finite _ tf hcf vf hvn
      have he : a = b ++ [c] := Option.some.inj (hvf.symm.trans hv)
      have hh := loop_barrier_to_below gf Gf p b c u vf hu hv _ (le_max_left 0 _) hLoop
        (q ⟨n,by omega⟩) (he ▸ hqy)
      change max 0 (C-Real.log (incomingLambda (patchCode (infiniteGraftedData d))
        (blackStub (infiniteGraftedData d) p) / Real.sqrt 2) -
        incomingLabel (gf.children p) vf.val/2) ≤ _ at hh
      rw [hlabel] at hh
      exact hh
    calc
      ENNReal.ofReal A≤ENNReal.ofReal (dist (graftedAreaRoot gf Gf)
          (graftProjection gf Gf (q ⟨n,by omega⟩))) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (dist (graftProjection gf Gf (q 0))
          (graftProjection gf Gf (q ⟨n,by omega⟩))) := by rw [hq0];rfl
      _ ≤ ∑ i : Fin n,graftedLinkCost gf (q i.castSucc) (q i.succ) :=
        graft_chain_cost_bound gf Gf n q
      _ = _ := hCost.symm
  have hInf : ENNReal.ofReal A≤graftedChainEDistance (infiniteGraftedData d) x y := by
    unfold graftedChainEDistance
    refine le_iInf fun n => le_iInf fun chain => ?_
    split_ifs with he
    · exact hAll n chain he.1 he.2
    · exact le_top
  change A≤(graftedChainEDistance (infiniteGraftedData d) x y).toReal
  have hA : 0≤A := le_max_left 0 _
  have hh := ENNReal.toReal_mono (G.finite x y) hInf
  rw [ENNReal.toReal_ofReal hA] at hh
  exact hh


/-- Label escape supplies actual finite ball support once the uniform
root decoration estimate is known for the literal finite completions. -/
theorem graftInfiniteStar_realization_of_uniform_origin (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (hEscape : ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel d.2.2.2.2.val k < M)
    (C : ℝ) (hOrigin : UniformOriginSiteLowerBound d C) :
    Nonempty (GraftDevelopingRealization (infiniteGraftedData d)) := by
  let g := infiniteGraftedData d
  let G := graftInfiniteStarMetric d hb
  have hP : ValidCode (patchCode g) := strict_free _ _ _ hb.1
  have hC (p : BlackPort d.1) : ValidCode (g.children p) := by
    by_cases hp : p = d.2.2.1
    · subst p
      change ValidCode (childrenFamily d (infiniteChildCode d.2.2.2.2) d.2.2.1)
      rw [childrenFamily_active]
      trivial
    · let j : OtherPort d.1 d.2.2.1 := ⟨p,hp⟩
      change ValidCode (childrenFamily d (infiniteChildCode d.2.2.2.2) j.val)
      rw [childrenFamily_other d _ j]
      exact strict_free _ _ _ (ho ⟨p,hp⟩)
  apply infiniteGraft_developingRealization_of_tail_exclusion d hP hC G
  intro r _hr
  let p := d.2.2.1
  let H := C - Real.log (incomingLambda (patchCode g) (blackStub g p) / Real.sqrt 2)
  obtain ⟨k,hk⟩ := hEscape (min (-1) (2*(H-r)))
  have hnz : k ≠ 0 := by
    intro he
    subst k
    have hh := hk.trans_le (min_le_left _ _)
    norm_num [trajectoryLabel] at hh
  let w := halfSpineGeometry d.2.2.2.2
  let vi : RealChildVertex (.inr w) := ⟨spineVertex w k,by intro he; cases he⟩
  have hcI : g.children p = infiniteChildCode d.2.2.2.2 := childrenFamily_active d _
  let v : RealChildVertex (g.children p) := hcI.symm ▸ vi
  have hAddr : v.val.val = some (spinePath w k) :=
    child_cast_address g p _ hcI vi
  have hLabel : incomingLabel (g.children p) v.val = trajectoryLabel d.2.2.2.2.val k :=
    (child_cast_label g p _ hcI vi).trans (actual_spineVertex_label w k)
  have hNonfirst : v.val.val ≠ some [] := by
    rw [hAddr]
    intro he
    have he' := congrArg List.length (Option.some.inj he)
    rw [spinePath_length] at he'
    exact hnz he'
  refine ⟨k,fun y hy => ?_⟩
  have hBelow := (actual_activeBelow_iff_portBelow d (infiniteChildCode d.2.2.2.2)
    (spinePath w k) y.1).mp hy
  have hy' : PortBelow g p (v.val.val.getD []) y.1 := by
    rw [hAddr,Option.getD_some]
    exact hBelow
  have h := graftInfiniteStar_barrier_of_uniform_origin d hb ho G C hOrigin p v hNonfirst y hy'
  rw [hLabel] at h
  have hR : r ≤ H - trajectoryLabel d.2.2.2.2.val k / 2 := by
    linarith only [hk.trans_le (min_le_right _ _)]
  exact hR.trans ((le_max_right 0 _).trans h)

end WP.V5.Brownian.BC.GraftDeterministic
