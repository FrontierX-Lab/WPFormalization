import Papers.WP.Proof.Local.PositiveGenusCutCount.Sum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCutCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.AnchoredLeading
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.RawFibre
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (hs : WP.Stable g n)

theorem one_le_actualClassSubsetCount_of_window
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q→ℕ)
    (J : Finset (RootedOrbits T S U h (g:=g) (n:=n))) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) (sigma : Window (A.model g n X) r W)
    (o : RootedOrbits T S U h (g:=g) (n:=n)) (ho : o∈J)
    (hIso : Nonempty ((descriptor (A.model g n X) (hc g n X) (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma).Isomorphism (T.cut o.val))) :
    1≤actualClassSubsetCount W0 T hs S U h J W X := by
  have hterm : 1≤trueShapeLengthSum A hc (sourceCuspEquiv W0 g n hs) (T.cut o.val) W (fun _=>1) X:=by
    have h:=ENNReal.le_tsum (f:=fun t : Window (A.model g n X) r W=>
      if Nonempty ((descriptor (A.model g n X) (hc g n X) (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) t).Isomorphism (T.cut o.val)) then (1:ℝ≥0∞) else 0) sigma
    convert h using 1
    · simp only [ite_eq_left hIso]
    · unfold trueShapeLengthSum
      apply tsum_congr
      intro t
      split_ifs <;> rfl
  unfold actualClassSubsetCount
  exact hterm.trans (Finset.single_le_sum
    (fun o _=>(bot_le : 0≤trueShapeLengthSum A hc (sourceCuspEquiv W0 g n hs) (T.cut o.val) W (fun _=>1) X)) ho)

/-- A TRUE realization of the actual descriptor produces its numeric class
and rootedClassSet membership INTERNALLY. Original cusp labels and every
self-paired edge remain fixed. No actual tuple is tagged by old orbitMem. -/
theorem actual_window_realization_counted
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hU : U.Nonempty)
    (h d : Fin q→ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16≤g)
    (W : ℝ) (X : G.Moduli g n (fun _=>0)) (sigma : Window (A.model g n X) r W)
    (R : S.Realization (descriptor (A.model g n X) (hc g n X) (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma))
    (hRoots : ∀i∈U,R.genus i=h i)
    (hCusps : ∀i∈U,cutCuspHistogram R.cusps i=d i) :
    1≤actualClassSubsetCount W0 T hs S U h (rootedClassSet T S U h d) W X := by
  obtain ⟨o,hIso,_⟩:=exists_unique_catalogue A T hc X (sourceCuspEquiv W0 g n hs X) sigma
  let R' : S.Realization (T.cut o):=realizationOfIsomorphism S R.genus R.cusps
    (hIso.some.symm.trans R.isomorphism)
  have hgR : R'.genus=R.genus:=realizationOfIsomorphism_genus S R.genus R.cusps _
  have hcR : R'.cusps=R.cusps:=realizationOfIsomorphism_cusps S R.genus R.cusps _
  have hRoots' : ∀i∈U,R'.genus i=h i:=by simpa only [hgR] using hRoots
  let ro : RootedOrbits T S U h (g:=g) (n:=n):=⟨o,⟨R',hRoots'⟩⟩
  have hro : ro∈rootedClassSet T S U h d:=
    (rootedClassSet_mem_iff_realization T S U h hS hU hlarge d ro).mpr
      ⟨R',hRoots',by simpa only [hcR] using hCusps⟩
  exact one_le_actualClassSubsetCount_of_window W0 T hs S U h _ W X sigma ro hro hIso

end WP.V5.Local.PositiveCutCount
