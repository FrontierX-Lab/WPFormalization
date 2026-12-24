import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Mean

/-! The exact two physical score rectangles on the fixed ordered path.
The scalar integral and the original orbit-window statistic use these same
windows, without replacing them by a common square of side delta. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.RandomGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading MeasureTheory Set
open scoped Classical ENNReal

def innerWindows (Q R delta:ℝ)(b:ℕ):Fin 2→Set ℝ:=
  ![Icc 0 delta,Icc 0 (min delta (R*((b:ℝ)-1)/Real.sqrt Q))]

def outerWindows (Q R delta:ℝ)(a b:ℕ):Fin 2→Set ℝ:=
  ![Icc 0 (min delta (R*((a:ℝ)+(b:ℝ)-1)/Real.sqrt Q)),Icc 0 delta]

lemma inner_windows_measurable (Q R delta:ℝ)(b:ℕ):
    ∀i,MeasurableSet (innerWindows Q R delta b i):=by intro i;fin_cases i <;> exact measurableSet_Icc
lemma outer_windows_measurable (Q R delta:ℝ)(a b:ℕ):
    ∀i,MeasurableSet (outerWindows Q R delta a b i):=by intro i;fin_cases i <;> exact measurableSet_Icc
lemma inner_windows_subset (Q R delta:ℝ)(b:ℕ):
    ∀i,innerWindows Q R delta b i⊆Icc (0:ℝ) delta:=by
  intro i x hx
  fin_cases i
  · exact hx
  · exact ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
lemma outer_windows_subset (Q R delta:ℝ)(a b:ℕ):
    ∀i,outerWindows Q R delta a b i⊆Icc (0:ℝ) delta:=by
  intro i x hx
  fin_cases i
  · exact ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  · exact hx

lemma source_rectangle_weight_identity (Q R delta:ℝ)(a b:ℕ):
    pantsWindowWeight 2 (innerWindows Q R delta b)+pantsWindowWeight 2 (outerWindows Q R delta a b)=
      nestedRectangleMoment Q R delta a b:=by
  rw [pants_window_weight_eq_product,pants_window_weight_eq_product,Fin.prod_univ_two,Fin.prod_univ_two]
  rfl

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}

def nestedPathRectangleStatistic (a b:ℕ)(R delta:ℝ)(X:G.Moduli g n (fun _=>0)):ℝ≥0∞:=
  subsetStatistic T pathSkeleton planarVertices (fun _=>0)
      (rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b))
      (pantsWindowTest (innerWindows (primitivePlanarEffectiveScale g n) R delta b)) X+
  subsetStatistic T pathSkeleton planarVertices (fun _=>0)
      (rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b))
      (pantsWindowTest (outerWindows (primitivePlanarEffectiveScale g n) R delta a b)) X

lemma nested_path_rectangle_measurable (MI:MirzakhaniIntegration G H T)(a b:ℕ)(R delta:ℝ):
    Measurable (nestedPathRectangleStatistic T (g:=g) (n:=n) a b R delta):=by
  exact (subsetStatistic_measurable T _ _ _ _ MI _
    (pantsWindowTest_measurable _ (inner_windows_measurable _ _ _ _))).add
    (subsetStatistic_measurable T _ _ _ _ MI _
    (pantsWindowTest_measurable _ (outer_windows_measurable _ _ _ _ _)))

theorem actual_nested_path_rectangle_mean_upper (MI:MirzakhaniIntegration G H T)
    (hg:3≤g)(hn:1≤n)(a b:ℕ)(hab:a+b≤n)(R delta:ℝ):
    (∫⁻X,nestedPathRectangleStatistic T (g:=g) (n:=n) a b R delta X ∂wpProbability G g n)≤
      ENNReal.ofReal (Real.exp (2*delta)*nestedPlanarPrefactor P g n a b*
        nestedRectangleMoment (primitivePlanarEffectiveScale g n) R delta a b):=by
  unfold nestedPathRectangleStatistic
  rw [lintegral_add_left (subsetStatistic_measurable T _ _ _ _ MI _
    (pantsWindowTest_measurable _ (inner_windows_measurable _ _ _ _)))]
  have h1:=actual_nested_path_window_mean_upper T MI hg hn a b hab (innerWindows (primitivePlanarEffectiveScale g n) R delta b)
    (inner_windows_measurable _ _ _ _) delta (inner_windows_subset _ _ _ _)
  have h2:=actual_nested_path_window_mean_upper T MI hg hn a b hab (outerWindows (primitivePlanarEffectiveScale g n) R delta a b)
    (outer_windows_measurable _ _ _ _ _) delta (outer_windows_subset _ _ _ _ _)
  apply (add_le_add h1 h2).trans_eq
  rw [←ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (nested_prefactor_nonneg P g n a b hn))
    (pants_window_weight_nonneg _ _ (inner_windows_measurable _ _ _ _) delta (inner_windows_subset _ _ _ _)))
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (nested_prefactor_nonneg P g n a b hn))
    (pants_window_weight_nonneg _ _ (outer_windows_measurable _ _ _ _ _) delta (outer_windows_subset _ _ _ _ _)))]
  rw [←mul_add,source_rectangle_weight_identity]

end WP.V5.Stage1.NestedPlanarOrbits
