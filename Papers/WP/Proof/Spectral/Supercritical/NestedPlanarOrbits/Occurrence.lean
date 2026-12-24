import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Probability

/-! An actual ordered curve pair with its SAME three-vertex cut realization
is counted by the constructed event. This does not assume a probability or
replace the remaining graph recognition for arbitrary nested planar pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.RandomGeometry WP.Critical WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.RootedNonleading MeasureTheory Set Finset
open scoped Classical ENNReal
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}

lemma realized_path_cusp_ranges (o:T.Orbit g n 2)(F:pathSkeleton.Realization (T.cut o))
    (hr:∀i∈planarVertices,F.genus i=0):
    1≤cutCuspHistogram F.cusps 1 ∧ 2≤cutCuspHistogram F.cusps 2 ∧
      cutCuspHistogram F.cusps 1+cutCuspHistogram F.cusps 2≤n:=by
  have h1:=F.stable (T.cut_stable o) (1:Fin 3)
  have h2:=F.stable (T.cut_stable o) (2:Fin 3)
  rw [hr 1 (by simp [planarVertices]),CutSkeleton.boundaryCount_cuspHistogram,path_degree] at h1
  rw [hr 2 (by simp [planarVertices]),CutSkeleton.boundaryCount_cuspHistogram,path_degree] at h2
  have hh:=cutCuspHistogram_sum F.cusps
  rw [Fin.sum_univ_three] at hh
  change Stable 0 (cutCuspHistogram F.cusps 1+2) at h1
  change Stable 0 (cutCuspHistogram F.cusps 2+1) at h2
  unfold Stable at h1 h2
  omega

/-- Complete original root/genus/cusp dictionary for THIS genuine cut
realization. The source large-genus threshold removes the old chosen-
realization convention; no equality of independent chosen witnesses is used. -/
lemma realized_path_class_membership (hg:17≤g)(o:T.Orbit g n 2)
    (F:pathSkeleton.Realization (T.cut o))(hr:∀i∈planarVertices,F.genus i=0):
    let p:RootedOrbits T pathSkeleton planarVertices (fun _=>0):=⟨o,F,hr⟩
    p∈rootedClassSet T pathSkeleton planarVertices (fun _=>0)
      (cuspNumbers n (cutCuspHistogram F.cusps 1) (cutCuspHistogram F.cusps 2)):=by
  let p:RootedOrbits T pathSkeleton planarVertices (fun _=>0):=⟨o,F,hr⟩
  have hu:(univ\planarVertices:Finset (Fin 3))={0}:=by
    ext i
    fin_cases i <;> simp [planarVertices]
  have hlarge:2*genusDeficit 2 3 planarVertices (fun _=>0)+((Finset.univ:Finset (Fin 3))\planarVertices).card+16≤g:=by
    simpa [genusDeficit,hu] using hg
  apply (rootedClassSet_mem_iff_realization T pathSkeleton planarVertices (fun _=>0) path_connected
    ⟨1,by simp [planarVertices]⟩ hlarge _ p).mpr
  refine ⟨F,hr,?_⟩
  intro i _
  exact cusp_histogram_determined F.cusps rfl rfl i

lemma actual_pair_one_le_path_window
    (a b:ℕ)(X:G.Moduli g n (fun _=>0))
    (p:RootedOrbits T pathSkeleton planarVertices (fun _=>0))
    (hp:p∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b))
    (gamma:Fin 2→H.Primitive g n X)(hgamma:T.orbitMem p.val X gamma)
    (I:Fin 2→Set ℝ)(hI:∀i,H.length (gamma i)∈I i):
    1≤ subsetStatistic T pathSkeleton planarVertices (fun _=>0)
      (rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b)) (pantsWindowTest I) X:=by
  have hw:pantsWindowTest I (fun i=>H.length (gamma i))=1:=by
    exact ite_eq_left hI
  have hh:(1:ℝ≥0∞)≤T.orbitSum p.val (pantsWindowTest I) X:=by
    rw [←hw]
    exact ENNReal.le_tsum (f:=fun t:{t:Fin 2→H.Primitive g n X//T.orbitMem p.val X t}=>
      pantsWindowTest I (fun i=>H.length (t.val i))) ⟨gamma,hgamma⟩
  apply hh.trans
  unfold subsetStatistic
  exact Finset.single_le_sum
    (f:=fun q:RootedOrbits T pathSkeleton planarVertices (fun _=>0)=>T.orbitSum q.val (pantsWindowTest I) X)
    (fun _ _=>zero_le) hp

lemma source_type_statistic_le_all (a b:ℕ)(ha:1≤a)(hb:2≤b)(hab:a+b≤n)
    (R delta:ℝ)(X:G.Moduli g n (fun _=>0)):
    nestedPathRectangleStatistic T a b R delta X≤allNestedPathStatistic T R delta X:=by
  let j:Fin n:=⟨a-1,by omega⟩
  let k:Fin n:=⟨b-2,by omega⟩
  have hja:j.val+1=a:=by dsimp [j];omega
  have hkb:k.val+2=b:=by dsimp [k];omega
  have h1:=Finset.single_le_sum
    (f:=fun i:Fin n=>if j.val+1+(i.val+2)≤n then
      nestedPathRectangleStatistic T (j.val+1) (i.val+2) R delta X else 0)
    (fun _ _=>zero_le) (mem_univ k)
  have h2:=Finset.single_le_sum
    (f:=fun l:Fin n=>∑i:Fin n,if l.val+1+(i.val+2)≤n then
      nestedPathRectangleStatistic T (l.val+1) (i.val+2) R delta X else 0)
    (fun _ _=>zero_le) (mem_univ j)
  simpa only [hja,hkb,ite_eq_left hab,allNestedPathStatistic] using h1.trans h2

/-- An actual pair with THIS complete original path cut is excluded outside
the genuine measurable bad event. The scalar condition is the literal inner
or outer sqrt(Q)-score cutoff, and the primitive periods are H.length. -/
theorem actual_path_pair_mem_event (hg:17≤g)(X:G.Moduli g n (fun _=>0))
    (o:T.Orbit g n 2)(F:pathSkeleton.Realization (T.cut o))
    (hr:∀i∈planarVertices,F.genus i=0)
    (gamma:Fin 2→H.Primitive g n X)(hgamma:T.orbitMem o X gamma)
    (R delta:ℝ)(hL:∀i,H.length (gamma i)∈Icc (0:ℝ) delta)
    (hlow:H.length (gamma 1)≤R*((cutCuspHistogram F.cusps 2:ℝ)-1)/Real.sqrt (primitivePlanarEffectiveScale g n) ∨
      H.length (gamma 0)≤R*((cutCuspHistogram F.cusps 1:ℝ)+(cutCuspHistogram F.cusps 2:ℝ)-1)/Real.sqrt (primitivePlanarEffectiveScale g n)):
    X∈nestedPathEvent T R delta:=by
  let a:=cutCuspHistogram F.cusps 1
  let b:=cutCuspHistogram F.cusps 2
  let p:RootedOrbits T pathSkeleton planarVertices (fun _=>0):=⟨o,F,hr⟩
  have hp:p∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b):=
    realized_path_class_membership T hg o F hr
  obtain ⟨ha,hb,hab⟩:=realized_path_cusp_ranges T o F hr
  have hs:1≤nestedPathRectangleStatistic T a b R delta X:=by
    rcases hlow with hi|ho
    · have hh:=actual_pair_one_le_path_window T a b X p hp gamma hgamma
        (innerWindows (primitivePlanarEffectiveScale g n) R delta b) (by
          intro i
          fin_cases i
          · exact hL 0
          · exact ⟨(hL 1).1,le_min (hL 1).2 hi⟩)
      exact hh.trans (le_add_right le_rfl)
    · have hh:=actual_pair_one_le_path_window T a b X p hp gamma hgamma
        (outerWindows (primitivePlanarEffectiveScale g n) R delta a b) (by
          intro i
          fin_cases i
          · exact ⟨(hL 0).1,le_min (hL 0).2 ho⟩
          · exact hL 1)
      exact hh.trans (le_add_left le_rfl)
  exact hs.trans (source_type_statistic_le_all T a b ha hb hab R delta X)

end WP.V5.Stage1.NestedPlanarOrbits
