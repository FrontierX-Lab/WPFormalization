import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyCountRows
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativeCheapSource

/-! Each original cheap geodesic region contributes to an actual native
sector count. The old orbit membership is immaterial to this cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving.Wrappers

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- The native six-row cover is obtained from the actual finite marked
component. The original sector conditions include the same cusp bound
and total, rather than individual, length cutoff. -/
theorem native_cheap_penalty_sector_cover {r : ℕ} (hr : 1 ≤ r) (hg : 1 ≤ g)
    {X : G.Moduli g n (fun _ => 0)} {W : ℝ}
    (σ : Window (A.model g n X) r W) (o : T.Orbit g n r) (c : Fin (T.cut o).components)
    (I : (descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface)
      (labels X) σ).Isomorphism (T.cut o))
    (hSide : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b) = c)
    (u θ : ℝ)
    (hd : 1 ≤ reducedCutComplexity (T.cut o) c)
    (hCusps : (CutGraphData.cuspCount (T.cut o) c : ℝ) ≤ θ * reducedCutComplexity (T.cut o) c)
    (hLength : (∑ i, (A.model g n X).curves.length (σ.val i)) ≤
      4 * Real.pi * u * reducedCutComplexity (T.cut o) c) :
    ∃ i : Fin 6, 1 ≤ nativePhysicalPenaltyCounts A hc T labels u θ X i := by
  let D := T.cut o
  let h := D.genus c
  let l := (planarOneBoundary D c).card
  let v := (planarTwoBoundaries D c).card
  let N := positiveComplement D c
  let w := N.card
  let p := ∑ j ∈ N, CutGraphData.degree D j
  have hdeg : CutGraphData.degree D c = r := degree_of_one_incidence D c hSide
  have hd_form : reducedCutComplexity (T.cut o) c = 2*(h:ℤ)-2+(r:ℤ) := by
    change reducedCutComplexity D c = _
    rw [reducedCutComplexity, hdeg]
  have hd_pos : (1:ℤ) ≤ 2*(h:ℤ)-2+(r:ℤ) := hd_form ▸ hd
  have hd_eq : (complexity h r : ℤ) = reducedCutComplexity D c := by
    change (complexity h r : ℤ) = reducedCutComplexity (T.cut o) c
    rw [hd_form]
    unfold complexity
    omega
  have hd_real : (complexity h r : ℝ) = (reducedCutComplexity D c : ℝ) := by exact_mod_cast hd_eq
  have hp : N.card ≤ p := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      (Finset.sum_le_sum (s:=N) (fun j _ => CutGraphData.degree_pos D hr (T.cut_connected o) j))
  have hE := actual_complement_euler T o c hr hSide
  have hr_eq : r = l + 2*v + p := hE.1
  have hg_eq : g + (l+v+w) = h + (∑ j ∈ N, D.genus j) + r := hE.2.1
  have hRank := D.edges_le (T.cut_stable o) (T.cut_euler o)
  have hGenus : h ≤ g := by omega
  have hLeaves : l ≤ r := by omega
  have hTwo : v ≤ r := by omega
  have hOther : w ≤ r := hp.trans (by omega)
  have hdPos : 1 ≤ complexity h r := by
    rw [← hd_eq] at hd
    exact_mod_cast hd
  have hCuspCard : (D.cuspSet {c}).card = CutGraphData.cuspCount D c := by
    unfold MulticurveCutData.cuspSet CutGraphData.cuspCount
    rw [Fintype.card_subtype]
    congr 1
    ext j
    simp
  have hCenter : PenaltySectorRoots D h l v w θ := by
    refine ⟨c,rfl,?_,hSide,rfl,rfl,rfl⟩
    rw [hCuspCard]
    apply Nat.le_floor
    simpa only [hd_real] using hCusps
  have hOne := one_le_native_penalty_sector_count A hc T labels h l v w θ
    (4 * Real.pi * u * (complexity h r : ℝ)) σ o I hCenter (by simpa only [hd_real] using hLength)
  by_cases hw : w = 0
  · have hN : positiveComplement D c = ∅ := Finset.card_eq_zero.mp hw
    obtain ⟨he, hh⟩ := actual_no_positive_complement_topology T o c hr hSide hN
    change r = l + 2*v at he
    have hvg : v ≤ g := by
      have hh' : g = h + v := hh.1
      omega
    have hh0 : h = g-v := by
      have hh' : g = h + v := hh.1
      omega
    have hd0 : complexity h r = 2*g-2+l := by
      have hh' : g = h + v := hh.1
      unfold complexity
      omega
    have hPos : 0 < l+2*v := by omega
    rw [hd0, hw, he, hh0] at hOne
    refine ⟨5,?_⟩
    change 1 ≤ nativeNoComplementPenaltyCount A hc T labels (3*g+n-3) u θ X
    unfold nativeNoComplementPenaltyCount
    refine le_trans ?_ (Finset.single_le_sum (a:=l) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega)))
    refine le_trans ?_ (Finset.single_le_sum (a:=v) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega)))
    rw [ite_eq_left hPos]
    exact hOne
  · have hWp : 1 ≤ w := Nat.pos_of_ne_zero hw
    by_cases hr₃ : 3 ≤ r
    · refine ⟨0, ?_⟩
      change 1 ≤ nativeLargePenaltyCount A hc T labels (3*g+n-3) g u θ X
      unfold nativeLargePenaltyCount
      refine le_trans ?_ (Finset.single_le_sum (a:=r) (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨hr₃,hRank⟩))
      refine le_trans ?_ (Finset.single_le_sum (a:=h) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (Finset.single_le_sum (a:=l) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (Finset.single_le_sum (a:=v) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega)))
      refine le_trans ?_ (Finset.single_le_sum (a:=w) (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨hWp,hOther⟩))
      rw [ite_eq_left hdPos]
      exact hOne
    · have hn : N.Nonempty := Finset.card_pos.mp hWp
      obtain ⟨hh,hv,hRows⟩ := actual_small_boundary_rows T o c hr (by omega) hSide hd hn
      change v = 0 at hv
      have hp₂ : p ≤ 2 := by omega
      have hGenusSum : w ≤ ∑ j ∈ N,D.genus j := by
        calc
          w = ∑ _j ∈ N, 1 := by simp [w]
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro j hj
            have hpj := Finset.single_le_sum (s:=N) (f:=CutGraphData.degree D)
              (fun _ _ => Nat.zero_le _) hj
            have hD := hE.2.2.2.2.1 j hj
            change (1:ℤ) ≤ 2*(D.genus j:ℤ)-2+CutGraphData.degree D j at hD
            change CutGraphData.degree D j ≤ p at hpj
            omega
      have hhp : h+p ≤ g := by omega
      have hRow (r₀ l₀ w₀ B : ℕ) (h₁ : r=r₀) (h₂ : l=l₀) (h₃ : w=w₀)
          (hb : h ≤ B) : 1 ≤ nativeSmallPenaltyRowCount A hc T labels r₀ l₀ w₀ B u θ X := by
        unfold nativeSmallPenaltyRowCount
        refine le_trans ?_ (Finset.single_le_sum (a:=h) (fun _ _ => zero_le)
          (Finset.mem_Icc.mpr ⟨hh,hb⟩))
        unfold complexity at hOne
        simpa only [h₁,h₂,hv,h₃] using hOne
      change ((r=1 ∧ l=0 ∧ p=1 ∧ w=1) ∨ (r=2 ∧ l=1 ∧ p=1 ∧ w=1) ∨
        (r=2 ∧ l=0 ∧ p=2 ∧ w=1) ∨ (r=2 ∧ l=0 ∧ p=2 ∧ w=2)) at hRows
      rcases hRows with h₁ | h₂ | h₃ | h₄
      · exact ⟨1,hRow 1 0 1 (g-1) h₁.1 h₁.2.1 h₁.2.2.2 (by omega)⟩
      · exact ⟨2,hRow 2 1 1 (g-1) h₂.1 h₂.2.1 h₂.2.2.2 (by omega)⟩
      · exact ⟨3,hRow 2 0 1 (g-2) h₃.1 h₃.2.1 h₃.2.2.2 (by omega)⟩
      · exact ⟨4,hRow 2 0 2 (g-2) h₄.1 h₄.2.1 h₄.2.2.2 (by omega)⟩

variable {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W₀)

include RG MI Slices in
/-- The WP sublevel of the exact native infimum is bounded by the genuine
row integrals, including all six sectors. -/
theorem source_native_penalty_measure_le_counts
    (hg : 3 ≤ g) (hgn : g ≤ n) (hst : Stable g n) (hLabels : SourceLabelsAgree A hc labels W₀ hst)
    (β u : ℝ) (hu : 0 < u) (hβu : 12 * Real.pi * u ≤ β) :
    let θ := 2 * Real.pi * (2*u) / (β - 2 * Real.pi * (2*u))
    wpProbability G g n {X | nativeGeodesicPenaltyInfimum (sourceLift W₀ g n hst X).group β ≤ u} ≤
      ∑ i : Fin 6, ∫⁻ X, physicalPenaltyCounts T (2*u) θ X i ∂wpProbability G g n := by
  dsimp only
  let θ := 2 * Real.pi * (2*u) / (β - 2 * Real.pi * (2*u))
  let f (i : Fin 6) (X : G.Moduli g n (fun _ => 0)) :=
    nativePhysicalPenaltyCounts A hc T labels (2*u) θ X i
  have h11 : (g,n) ≠ (1,1) := fun he => by have h := congrArg Prod.fst he; omega
  have h20 : (g,n) ≠ (2,0) := fun he => by have h := congrArg Prod.fst he; omega
  have hF (i : Fin 6) := native_physical_penalty_counts_integrals A hc T labels RG MI W₀ Slices
    hst hLabels h11 h20 (2*u) θ i
  calc
    _ ≤ ∑ i : Fin 6, ∫⁻ X, f i X ∂wpProbability G g n := by
      rw [← lintegral_finsetSum _ (fun i _ => (hF i).1)]
      apply meas_le_lintegral₀ (Finset.measurable_sum _ (fun i _ => (hF i).1)).aemeasurable
      intro X hX
      obtain ⟨r,hr,_,L,σ,o,c,⟨I⟩,hSide,hd,ha,hL,_,_⟩ :=
        source_native_geodesic_penalty_sublevel_shape A hc W₀ T hst X (labels X) hgn β u hu hβu hX
      obtain ⟨i,hi⟩ := native_cheap_penalty_sector_cover A hc T labels hr (by omega)
        σ o c I hSide (2*u) θ hd ha hL
      exact hi.trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    _ = _ := Finset.sum_congr rfl (fun i _ => (hF i).2)

end WP.V5.Stage1.DenseCuspZero
