import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Path
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.PhysicalBoundary

/-! Actual T.cut class counting through all individually labelled cusps.
No class cardinality, preferred cut realization or orbit moment is a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.Critical WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.NestedPlanar Finset
open scoped Classical

def cuspHistogram (n a b:ℕ):Fin 3→₀ℕ:=Finsupp.equivFunOnFinite.symm (cuspNumbers n a b)

lemma cusp_histogram_sum (n a b:ℕ)(hab:a+b≤n):
    (cuspHistogram n a b).sum (fun _ m=>m)=n:=by
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  change (∑i:Fin 3,cuspNumbers n a b i)=n
  rw [Fin.sum_univ_three]
  change n-a-b+a+b=n
  omega

lemma original_nested_label_count (n a b:ℕ)(hab:a+b≤n):
    ((univ.filter (fun sigma:Fin n→Fin 3=>cutCuspHistogram sigma=cuspHistogram n a b)).card:ℝ)=
      (n.choose (a+b):ℝ)*((a+b).choose b:ℝ):=by
  rw [cutCuspLabels_card_real n 3 _ (cusp_histogram_sum n a b hab),Fin.prod_univ_three]
  change (n.factorial:ℝ)/(((n-a-b).factorial:ℝ)*(a.factorial:ℝ)*(b.factorial:ℝ))=_
  rw [Nat.cast_choose ℝ hab,Nat.cast_choose ℝ (show b≤a+b by omega),Nat.add_sub_cancel_right]
  rw [Nat.sub_sub]
  field_simp

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}

lemma selected_genus (o:RootedOrbits T pathSkeleton planarVertices (fun _=>0) (g:=g) (n:=n)):
    selectedGenus T pathSkeleton planarVertices (fun _=>0) o=rootGenus g:=by
  apply genus_determined _
    (selectedRealization_roots T pathSkeleton planarVertices (fun _=>0) o)
  exact realization_euler T pathSkeleton o.val (selectedRealization T pathSkeleton planarVertices (fun _=>0) o)

lemma selected_cusps_injective:
    Function.Injective (selectedCusps T pathSkeleton planarVertices (fun _=>0) (g:=g) (n:=n)):=by
  intro o p he
  apply selectedAssignment_injective T pathSkeleton planarVertices (fun _=>0) path_connected
  apply Subtype.ext
  change (selectedGenus T pathSkeleton planarVertices (fun _=>0) o,
      selectedCusps T pathSkeleton planarVertices (fun _=>0) o)=
    (selectedGenus T pathSkeleton planarVertices (fun _=>0) p,
      selectedCusps T pathSkeleton planarVertices (fun _=>0) p)
  rw [selected_genus T o,selected_genus T p,he]

lemma original_nested_class_label_injection (a b:ℕ):
    (rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n)).card≤
      (univ.filter (fun sigma:Fin n→Fin 3=>cutCuspHistogram sigma=cuspHistogram n a b)).card:=by
  apply Finset.card_le_card_of_injOn (selectedCusps T pathSkeleton planarVertices (fun _=>0))
  · intro o ho
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hh:∀i∈planarVertices,cutCuspHistogram (selectedCusps T pathSkeleton planarVertices (fun _=>0) o) i=cuspNumbers n a b i:=
      (Finset.mem_filter.mp ho).2
    apply Finsupp.ext
    exact cusp_histogram_determined _ (by simpa [cuspNumbers] using hh 1 (by simp [planarVertices]))
      (by simpa [cuspNumbers] using hh 2 (by simp [planarVertices]))
  · intro o _ p _ he
    exact selected_cusps_injective T he

lemma original_nested_class_count_upper (a b:ℕ)(hab:a+b≤n):
    ((rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n)).card:ℝ)≤
      (n.choose (a+b):ℝ)*((a+b).choose b:ℝ):=by
  rw [←original_nested_label_count n a b hab]
  exact_mod_cast original_nested_class_label_injection T (g:=g) a b

/-- Every actual cut in THIS source class has exactly the original three
zero-boundary volume factors, without any fixed-type volume maximum. -/
lemma original_nested_class_zero_volume (a b:ℕ)
    (o:RootedOrbits T pathSkeleton planarVertices (fun _=>0) (g:=g) (n:=n))
    (ho:o∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b)):
    (T.cut o.val).volumeProduct G (fun _=>0)=
      volumeModel P g (n-a-b+1)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1):=by
  have hh:∀i,cutCuspHistogram (selectedCusps T pathSkeleton planarVertices (fun _=>0) o) i=cuspNumbers n a b i:=by
    have hr:∀i∈planarVertices,cutCuspHistogram (selectedCusps T pathSkeleton planarVertices (fun _=>0) o) i=cuspNumbers n a b i:=
      (Finset.mem_filter.mp ho).2
    exact cusp_histogram_determined _ (by simpa [cuspNumbers] using hr 1 (by simp [planarVertices]))
      (by simpa [cuspNumbers] using hr 2 (by simp [planarVertices]))
  rw [selected_volume_eq T pathSkeleton planarVertices (fun _=>0) o (fun _=>0) (fun _=>le_rfl)]
  rw [cut_zero_volume_product G _ (selectedAllocation_stable T pathSkeleton planarVertices (fun _=>0) o)]
  have hbc (i:Fin 3):
      (pathSkeleton.cutData (selectedGenus T pathSkeleton planarVertices (fun _=>0) o)
        (selectedCusps T pathSkeleton planarVertices (fun _=>0) o)).boundaryCount i=
          cuspNumbers n a b i+(![1,2,1]:Fin 3→ℕ) i:=by
    rw [CutSkeleton.boundaryCount_cuspHistogram,hh,path_degree]
  calc
    _=∏i:Fin 3,volumeModel P (selectedGenus T pathSkeleton planarVertices (fun _=>0) o i)
        (cuspNumbers n a b i+(![1,2,1]:Fin 3→ℕ) i):=by
      apply Finset.prod_congr rfl
      intro i _
      rw [hbc i]
      rfl
    _=_:=by rw [selected_genus T o,Fin.prod_univ_three];rfl


/-- The actual full class sum is bounded by the original labelled prefactor.
All a,b allocations and the endpoint a+b=n are valid; no MI is assumed. -/
theorem actual_nested_class_zero_prefactor_upper (hg:2≤g)(hn:1≤n)(a b:ℕ)(hab:a+b≤n):
    (∑o∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n),
      (T.cut o.val).volumeProduct G (fun _=>0))/cuspVolume G g n≤
      nestedPlanarPrefactor P g n a b:=by
  rw [Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]
  have hprod:0≤volumeModel P g (n-a-b+1)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1):=
    mul_nonneg (mul_nonneg (volumeModel_nonneg_nonempty P g _ (by omega))
      (volumeModel_nonneg_nonempty P 0 _ (by omega))) (volumeModel_nonneg_nonempty P 0 _ (by omega))
  have hv:0≤volumeModel P g n:=volumeModel_nonneg_nonempty P g n hn
  have he:(∑o∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n),
      (T.cut o.val).volumeProduct G (fun _=>0))=
      ((rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n)).card:ℝ)*
        (volumeModel P g (n-a-b+1)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1)):=by
    rw [Finset.sum_congr rfl (fun o ho=>original_nested_class_zero_volume T a b o ho),Finset.sum_const,nsmul_eq_mul]
  rw [he]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (original_nested_class_count_upper T a b hab) hprod) hv).trans_eq (by unfold nestedPlanarPrefactor;ring)

end WP.V5.Stage1.NestedPlanarOrbits
