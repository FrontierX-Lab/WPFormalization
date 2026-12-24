import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Local orbit-domain measures agree on the overlap of two quotient
charts, with the actual finite stabilizer normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set MeasureTheory Filter
open scoped Pointwise ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {K X Q : Type*} [Group K] [MulAction K X]

private def translated (g : K) (V : Set X) : Set X := (fun x => g • x) '' V

private theorem translated_mem_iff {g : K} {V : Set X} {x : X} :
    x ∈ translated g V ↔ g⁻¹ • x ∈ V := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [inv_smul_smul] using hy
  · intro hx
    exact ⟨g⁻¹ • x,hx,smul_inv_smul g x⟩

private theorem translated_refines_fibres (π : X → Q)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (g : K) (x : X) : π (g • x) = π x :=
  ((hfib x (g • x)).mpr ⟨g,rfl⟩).symm

theorem orbitChart_translateCount (π : X → Q)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (V : Set X) (H : Subgroup K) [Finite H]
    (hInv : ∀ h : H, translated h.val V = V)
    (hSep : ∀ g : K, g ∉ H → Disjoint (translated g V) V)
    {x : X} (hx : π x ∈ π '' V) :
    (∑' g : K, (translated g V).indicator (fun _ => (1:ℝ≥0∞)) x) = Nat.card H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨k,hk⟩ := (hfib y x).mp hxy
  let e : H ↪ K := ⟨fun h => k*(h : K),fun a b he => Subtype.ext (mul_left_cancel he)⟩
  let S := Finset.univ.map e
  have hKey (g : K) : x ∈ translated g V ↔ k⁻¹*g ∈ H := by
    constructor
    · rintro ⟨z,hz,hgz⟩
      by_contra h
      have hMem : y ∈ translated (k⁻¹*g) V := by
        refine ⟨z,hz,?_⟩
        change g • z = x at hgz
        change (k⁻¹*g) • z = y
        rw [mul_smul,hgz,← hk,inv_smul_smul]
      exact disjoint_left.mp (hSep (k⁻¹*g) h) hMem hy
    · intro hg
      have hM : y ∈ translated (k⁻¹*g) V := by
        rw [hInv (⟨_,hg⟩ : H)]
        exact hy
      obtain ⟨z,hz,he⟩ := hM
      refine ⟨z,hz,?_⟩
      change (k⁻¹*g) • z = y at he
      change g • z = x
      rw [← hk,← he,mul_smul,smul_inv_smul]
  have hS (g : K) : g ∈ S ↔ x ∈ translated g V := by
    rw [hKey,Finset.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      change k⁻¹*(k*(a : K)) ∈ H
      rw [inv_mul_cancel_left]
      exact a.property
    · intro hg
      refine ⟨⟨k⁻¹*g,hg⟩,Finset.mem_univ _,?_⟩
      change k*(k⁻¹*g) = g
      exact mul_inv_cancel_left _ _
  rw [tsum_eq_sum (s := S) (fun g hg => indicator_of_notMem (fun h => hg ((hS g).mpr h)) _)]
  calc
    _ = ∑ g ∈ S, (1:ℝ≥0∞) :=
      Finset.sum_congr rfl (fun g hg => indicator_of_mem ((hS g).mp hg) _)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_map,Finset.card_univ,
      Nat.card_eq_fintype_card]

variable [MeasurableSpace X] [MeasurableSpace Q]

private theorem translated_measurable {mu : Measure X}
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) mu mu)
    {V : Set X} (hV : MeasurableSet V) (g : K) : MeasurableSet (translated g V) := by
  have hEq : translated g V = (fun x : X => g⁻¹ • x) ⁻¹' V := by
    ext x
    exact translated_mem_iff
  rw [hEq]
  exact hV.preimage (hPres g⁻¹).measurable

omit [MeasurableSpace Q] in
private theorem orbitChart_sum_translateMass [Countable K] (mu : Measure X) (π : X → Q)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) mu mu)
    (D V : Set X) (hD : D ⊆ π ⁻¹' (π '' V)) (hDM : MeasurableSet D) (hVM : MeasurableSet V)
    (H : Subgroup K) [Finite H]
    (hInv : ∀ h : H, translated h.val V = V)
    (hSep : ∀ g : K, g ∉ H → Disjoint (translated g V) V) :
    (∑' g : K, mu (D ∩ translated g V)) = (Nat.card H : ℝ≥0∞)*mu D := by
  let f (g : K) := (translated g V).indicator (fun _ : X => (1:ℝ≥0∞))
  have hMeas (g : K) : Measurable (f g) :=
    measurable_const.indicator (translated_measurable hPres hVM g)
  have hInt (g : K) : (∫⁻ x in D, f g x ∂mu) = mu (D ∩ translated g V) := by
    change (∫⁻ x in D, (translated g V).indicator (1 : X → ℝ≥0∞) x ∂mu) = _
    rw [lintegral_indicator_one (translated_measurable hPres hVM g),
      Measure.restrict_apply (translated_measurable hPres hVM g),inter_comm]
  calc
    _ = ∑' g : K, (∫⁻ x in D, f g x ∂mu) := tsum_congr (fun g => (hInt g).symm)
    _ = ∫⁻ x in D, ∑' g : K, f g x ∂mu := (lintegral_tsum (fun g => (hMeas g).aemeasurable)).symm
    _ = ∫⁻ _ in D, (Nat.card H : ℝ≥0∞) ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hDM] with x hx
      exact orbitChart_translateCount π hfib V H hInv hSep (hD hx)
    _ = _ := setLIntegral_const D _

/-- On an overlap, local orbit-sheet masses have the exact prospective
stabilizer denominators, independently of the chosen chart domains. -/
theorem orbitChart_overlapMass [Countable K] (mu : Measure X) (π : X → Q)
    (hπ : Measurable π) (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) mu mu)
    (U V : Set X) (hUM : MeasurableSet U) (hVM : MeasurableSet V)
    (HU HV : Subgroup K) [Finite HU] [Finite HV]
    (hUInv : ∀ h : HU, translated h.val U = U)
    (hUSep : ∀ g : K, g ∉ HU → Disjoint (translated g U) U)
    (hVInv : ∀ h : HV, translated h.val V = V)
    (hVSep : ∀ g : K, g ∉ HV → Disjoint (translated g V) V)
    (S : Set Q) (hSM : MeasurableSet S) (hS : S ⊆ (π '' U) ∩ (π '' V)) :
    (Nat.card HV : ℝ≥0∞)*mu (U ∩ π ⁻¹' S) =
      (Nat.card HU : ℝ≥0∞)*mu (V ∩ π ⁻¹' S) := by
  let A := U ∩ π ⁻¹' S
  let B := V ∩ π ⁻¹' S
  have hAS : A ⊆ π ⁻¹' (π '' V) := fun _ hx => (hS hx.2).2
  have hBS : B ⊆ π ⁻¹' (π '' U) := fun _ hx => (hS hx.2).1
  have hAM := hUM.inter (hSM.preimage hπ)
  have hBM := hVM.inter (hSM.preimage hπ)
  have hA := orbitChart_sum_translateMass mu π hfib hPres A V hAS hAM hVM HV hVInv hVSep
  have hB := orbitChart_sum_translateMass mu π hfib hPres B U hBS hBM hUM HU hUInv hUSep
  have hTerm (g : K) : mu (A ∩ translated g V) = mu (B ∩ translated g⁻¹ U) := by
    have hEq : A ∩ translated g V = (fun x : X => g⁻¹ • x) ⁻¹' (B ∩ translated g⁻¹ U) := by
      ext x
      change (x ∈ U ∧ π x ∈ S) ∧ x ∈ translated g V ↔
        (g⁻¹ • x ∈ V ∧ π (g⁻¹ • x) ∈ S) ∧ g⁻¹ • x ∈ translated g⁻¹ U
      rw [translated_mem_iff,translated_mem_iff,inv_inv,smul_inv_smul,
        translated_refines_fibres π hfib g⁻¹ x]
      tauto
    calc
      _ = mu ((fun x : X => g⁻¹ • x) ⁻¹' (B ∩ translated g⁻¹ U)) := congrArg mu hEq
      _ = _ := by
        have hp := hPres g⁻¹
        rw [← Measure.map_apply hp.measurable
          (hBM.inter (translated_measurable hPres hUM g⁻¹)), hp.map_eq]
  calc
    _ = ∑' g : K, mu (A ∩ translated g V) := hA.symm
    _ = ∑' g : K, mu (B ∩ translated g⁻¹ U) := tsum_congr hTerm
    _ = ∑' g : K, mu (B ∩ translated g U) :=
      (Equiv.inv K).tsum_eq (fun g => mu (B ∩ translated g U))
    _ = _ := hB

private theorem normalized_overlap_eq {a b x y : ℝ≥0∞}
    (ha : a ≠ 0) (haf : a ≠ ⊤) (hb : b ≠ 0) (hbf : b ≠ ⊤)
    (h : b*x = a*y) : a⁻¹*x = b⁻¹*y := by
  have hA : a⁻¹*a = 1 := ENNReal.inv_mul_cancel ha haf
  have hB : b⁻¹*b = 1 := ENNReal.inv_mul_cancel hb hbf
  calc
    _ = (a⁻¹*b⁻¹)*(b*x) := by rw [mul_assoc,← mul_assoc b⁻¹ b x,hB,one_mul]
    _ = (a⁻¹*b⁻¹)*(a*y) := congrArg ((a⁻¹*b⁻¹)*·) h
    _ = _ := by rw [mul_comm a⁻¹ b⁻¹,mul_assoc,← mul_assoc a⁻¹ a y,hA,one_mul]

/-- Full orbifold measure uniqueness across independently chosen countable
atlases with the same marked measure and the same action. -/
theorem orbitAtlas_measure_unique [Countable K] (mu : Measure X) (π : X → Q)
    (hπ : Measurable π) (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) mu mu)
    (m₁ m₂ : Measure Q) (U V : ℕ → Set X) (HU HV : ℕ → Subgroup K)
    (hUF : ∀ i, Finite (HU i)) (hVF : ∀ i, Finite (HV i))
    (hUM : ∀ i, MeasurableSet (U i)) (hVM : ∀ i, MeasurableSet (V i))
    (hIU : ∀ i, MeasurableSet (π '' U i)) (hIV : ∀ i, MeasurableSet (π '' V i))
    (hUInv : ∀ i (h : HU i), translated h.val (U i) = U i)
    (hUSep : ∀ i (g : K), g ∉ HU i → Disjoint (translated g (U i)) (U i))
    (hVInv : ∀ i (h : HV i), translated h.val (V i) = V i)
    (hVSep : ∀ i (g : K), g ∉ HV i → Disjoint (translated g (V i)) (V i))
    (hCovU : (⋃ i, π '' U i) = univ) (hCovV : (⋃ i, π '' V i) = univ)
    (h₁ : ∀ i, m₁.restrict (π '' U i) =
      ((Nat.card (HU i) : ℝ≥0∞))⁻¹ • (mu.restrict (U i)).map π)
    (h₂ : ∀ i, m₂.restrict (π '' V i) =
      ((Nat.card (HV i) : ℝ≥0∞))⁻¹ • (mu.restrict (V i)).map π) :
    m₁ = m₂ := by
  let W (ij : ℕ × ℕ) := (π '' U ij.1) ∩ (π '' V ij.2)
  have hCov : (⋃ ij, W ij) = univ := by
    apply eq_univ_iff_forall.mpr
    intro q
    obtain ⟨i,hi⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp hCovU q)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp hCovV q)
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  apply Measure.ext_of_iUnion_eq_univ hCov
  rintro ⟨i,j⟩
  ext A hA
  let S := A ∩ W (i,j)
  have hSM : MeasurableSet S := hA.inter ((hIU i).inter (hIV j))
  have hS : S ⊆ (π '' U i) ∩ (π '' V j) := inter_subset_right
  have hSU : S ⊆ π '' U i := hS.trans inter_subset_left
  have hSV : S ⊆ π '' V j := hS.trans inter_subset_right
  have hL : m₁ S = ((Nat.card (HU i) : ℝ≥0∞))⁻¹*mu (U i ∩ π ⁻¹' S) := by
    have he := congrArg (fun m : Measure Q => m S) (h₁ i)
    rw [Measure.restrict_apply hSM,inter_eq_left.mpr hSU,Measure.smul_apply,
      Measure.map_apply hπ hSM,Measure.restrict_apply (hSM.preimage hπ),inter_comm] at he
    exact he
  have hR : m₂ S = ((Nat.card (HV j) : ℝ≥0∞))⁻¹*mu (V j ∩ π ⁻¹' S) := by
    have he := congrArg (fun m : Measure Q => m S) (h₂ j)
    rw [Measure.restrict_apply hSM,inter_eq_left.mpr hSV,Measure.smul_apply,
      Measure.map_apply hπ hSM,Measure.restrict_apply (hSM.preimage hπ),inter_comm] at he
    exact he
  let : Finite (HU i) := hUF i
  let : Finite (HV j) := hVF j
  have hu : (Nat.card (HU i):ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := HU i)).ne'
  have hv : (Nat.card (HV j):ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := HV j)).ne'
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  change m₁ S = m₂ S
  rw [hL,hR]
  exact normalized_overlap_eq hu (ENNReal.natCast_ne_top _) hv (ENNReal.natCast_ne_top _)
    (orbitChart_overlapMass mu π hπ hfib hPres (U i) (V j) (hUM i) (hVM j) (HU i) (HV j)
      (hUInv i) (hUSep i) (hVInv j) (hVSep j) S hSM hS)

/-- The normalized Fenchel–Nielsen chart measures glue on the actual orbit
quotient. Use the first chart containing each quotient point. -/
theorem exists_orbitAtlas_measure [Countable K] (μ : Measure X) (π : X → Q)
    (hπ : Measurable π) (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (U : ℕ → Set X) (H : ℕ → Subgroup K)
    (hF : ∀ i, Finite (H i)) (hU : ∀ i, MeasurableSet (U i))
    (hI : ∀ i, MeasurableSet (π '' U i))
    (hInv : ∀ i (h : H i), translated h.val (U i) = U i)
    (hSep : ∀ i (g : K), g ∉ H i → Disjoint (translated g (U i)) (U i))
    (hCover : (⋃ i, π '' U i) = univ) :
    ∃ ν : Measure Q, ∀ i, ν.restrict (π '' U i) =
      ((Nat.card (H i) : ℝ≥0∞))⁻¹ • ((μ.restrict (U i)).map π) := by
  let V (i : ℕ) := π '' U i
  let m (i : ℕ) : Measure Q := ((Nat.card (H i) : ℝ≥0∞))⁻¹ • ((μ.restrict (U i)).map π)
  have hLocal (i j : ℕ) (A : Set Q) (hA : MeasurableSet A) (hsub : A ⊆ V i ∩ V j) :
      m i A = m j A := by
    let : Finite (H i) := hF i
    let : Finite (H j) := hF j
    have hi : (Nat.card (H i) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H i)).ne'
    have hj : (Nat.card (H j) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H j)).ne'
    simp only [m, Measure.smul_apply, Measure.map_apply hπ hA,
      Measure.restrict_apply (hA.preimage hπ), smul_eq_mul, inter_comm (π ⁻¹' A)]
    exact normalized_overlap_eq hi (ENNReal.natCast_ne_top _) hj (ENNReal.natCast_ne_top _)
      (orbitChart_overlapMass μ π hπ hfib hPres (U i) (U j) (hU i) (hU j)
        (H i) (H j) (hInv i) (hSep i) (hInv j) (hSep j) A hA hsub)
  have hSupport (j : ℕ) : (m j).restrict (V j) = m j := by
    ext A hA
    have hPre : π ⁻¹' (A ∩ V j) ∩ U j = (π ⁻¹' A) ∩ U j := by
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
        fun hx => ⟨⟨hx.1, mem_image_of_mem π hx.2⟩, hx.2⟩⟩
    have hAV : MeasurableSet (A ∩ V j) := hA.inter (hI j)
    rw [Measure.restrict_apply hA]
    simp only [m, Measure.smul_apply]
    rw [Measure.map_apply hπ hAV, Measure.map_apply hπ hA,
      Measure.restrict_apply (hAV.preimage hπ), Measure.restrict_apply (hA.preimage hπ), hPre]
  let D := disjointed V
  have hD : ∀ i, MeasurableSet (D i) := MeasurableSet.disjointed hI
  refine ⟨Measure.sum (fun i => (m i).restrict (D i)), ?_⟩
  intro j
  ext A hA
  let S := A ∩ V j
  have hS : MeasurableSet S := hA.inter (hI j)
  rw [Measure.restrict_apply hA, Measure.sum_apply _ hS]
  calc
    (∑' i, (m i).restrict (D i) S) = ∑' i, (m j).restrict (D i) S := by
      apply tsum_congr
      intro i
      rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
      refine hLocal i j _ (hS.inter (hD i)) ?_
      exact fun _ hx => ⟨disjointed_subset V i hx.2, hx.1.2⟩
    _ = (m j).restrict (⋃ i, D i) S :=
      (Measure.restrict_iUnion_apply (disjoint_disjointed V) hD hS).symm
    _ = m j A := by
      change (m j).restrict (⋃ i, disjointed V i) S = m j A
      rw [iUnion_disjointed, show (⋃ i, V i) = univ from hCover, Measure.restrict_univ]
      exact (Measure.restrict_apply hA).symm.trans (congrArg (fun ν : Measure Q => ν A) (hSupport j))

/-- Any measurable set of marked representatives meeting every orbit bounds
the total quotient mass. Stabilizers act with their actual multiplicities. -/
theorem orbitAtlas_measure_univ_le [Countable K] (μ : Measure X) (ν : Measure Q)
    (π : X → Q) (hπ : Measurable π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (U : ℕ → Set X) (H : ℕ → Subgroup K)
    (hF : ∀ i, Finite (H i)) (hU : ∀ i, MeasurableSet (U i))
    (hI : ∀ i, MeasurableSet (π '' U i))
    (hInv : ∀ i (h : H i), translated h.val (U i) = U i)
    (hSep : ∀ i (g : K), g ∉ H i → Disjoint (translated g (U i)) (U i))
    (hCover : (⋃ i, π '' U i) = univ)
    (hν : ∀ i, ν.restrict (π '' U i) =
      ((Nat.card (H i) : ℝ≥0∞))⁻¹ • ((μ.restrict (U i)).map π))
    (S : Set X) (hS : MeasurableSet S) (hSurj : π '' S = univ) :
    ν univ ≤ μ S := by
  let V (i : ℕ) := π '' U i
  let D := disjointed V
  let B (i : ℕ) := S ∩ π ⁻¹' (D i)
  have hD : ∀ i, MeasurableSet (D i) := MeasurableSet.disjointed hI
  have hDUnion : ⋃ i, D i = univ := iUnion_disjointed.trans hCover
  have hDDisj := disjoint_disjointed V
  have hBM (i : ℕ) : MeasurableSet (B i) := hS.inter ((hD i).preimage hπ)
  have hBV (i : ℕ) : B i ⊆ π ⁻¹' (V i) :=
    fun _ hx => disjointed_subset V i hx.2
  have hMass (i : ℕ) : ν (D i) ≤ μ (B i) := by
    let : Finite (H i) := hF i
    let c : ℝ≥0∞ := Nat.card (H i)
    have hc : c ≠ 0 := by
      change (Nat.card (H i) : ℝ≥0∞) ≠ 0
      exact_mod_cast (Nat.card_pos (α := H i)).ne'
    have hct : c ≠ ⊤ := ENNReal.natCast_ne_top _
    have hRead : ν (D i) = c⁻¹ * μ (U i ∩ π ⁻¹' (D i)) := by
      have he := congrArg (fun m : Measure Q => m (D i)) (hν i)
      rw [Measure.restrict_apply (hD i), inter_eq_left.mpr (disjointed_subset V i),
        Measure.smul_apply, Measure.map_apply hπ (hD i),
        Measure.restrict_apply ((hD i).preimage hπ), inter_comm] at he
      exact he
    have hSub : U i ∩ π ⁻¹' (D i) ⊆ ⋃ g : K, U i ∩ translated g (B i) := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := eq_univ_iff_forall.mp hSurj (π x)
      obtain ⟨g, hg⟩ := (hfib y x).mp hyx
      refine mem_iUnion.mpr ⟨g, hx.1, y, ⟨hy, ?_⟩, hg⟩
      change π y ∈ D i
      rw [hyx]
      exact hx.2
    have hTerm (g : K) : μ (U i ∩ translated g (B i)) =
        μ (B i ∩ translated g⁻¹ (U i)) := by
      have hEq : U i ∩ translated g (B i) =
          (fun x : X => g⁻¹ • x) ⁻¹' (B i ∩ translated g⁻¹ (U i)) := by
        ext x
        change (x ∈ U i ∧ x ∈ translated g (B i)) ↔
          (g⁻¹ • x ∈ B i ∧ g⁻¹ • x ∈ translated g⁻¹ (U i))
        rw [translated_mem_iff, translated_mem_iff, inv_inv, smul_inv_smul, and_comm]
      rw [hEq, ← Measure.map_apply (hPres g⁻¹).measurable
        ((hBM i).inter (translated_measurable hPres (hU i) g⁻¹)), (hPres g⁻¹).map_eq]
    have hUnfold : (∑' g : K, μ (U i ∩ translated g (B i))) = c * μ (B i) := by
      calc
        (∑' g : K, μ (U i ∩ translated g (B i))) =
            ∑' g : K, μ (B i ∩ translated g⁻¹ (U i)) := tsum_congr hTerm
        _ = ∑' g : K, μ (B i ∩ translated g (U i)) :=
          (Equiv.inv K).tsum_eq (fun g => μ (B i ∩ translated g (U i)))
        _ = c * μ (B i) := orbitChart_sum_translateMass μ π hfib hPres (B i) (U i)
          (hBV i) (hBM i) (hU i) (H i) (hInv i) (hSep i)
    have hBound := (measure_mono (μ := μ) hSub).trans
      (measure_iUnion_le (μ := μ) (fun g : K => U i ∩ translated g (B i)))
    rw [hUnfold] at hBound
    calc
      ν (D i) = c⁻¹ * μ (U i ∩ π ⁻¹' (D i)) := hRead
      _ ≤ c⁻¹ * (c * μ (B i)) := by gcongr
      _ = μ (B i) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
  have hBUnion : (⋃ i, B i) = S := by
    simp only [B, ← inter_iUnion, ← preimage_iUnion, hDUnion, preimage_univ, inter_univ]
  have hBDisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    exact disjoint_left.mpr (fun _ hi hj => disjoint_left.mp (hDDisj hij) hi.2 hj.2)
  calc
    ν univ = ∑' i, ν (D i) := by rw [← hDUnion, measure_iUnion hDDisj hD]
    _ ≤ ∑' i, μ (B i) := ENNReal.tsum_le_tsum hMass
    _ = μ S := by rw [← hBUnion, measure_iUnion hBDisj hBM]

omit [MeasurableSpace X] [MeasurableSpace Q] in
/-- A single nonempty open orbifold chart with finite stabilizer forces
countability of the acting group on a separable marked space. -/
theorem orbitChart_group_countable [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    (hCont : ∀ g : K, Continuous (fun x : X => g • x))
    (V : Set X) (hV : IsOpen V) (hV₀ : V.Nonempty)
    (H : Subgroup K) [Finite H]
    (hInv : ∀ h : H, translated h.val V = V)
    (hSep : ∀ g : K, g ∉ H → Disjoint (translated g V) V) :
    Countable K := by
  classical
  let D (g : K) := translated g V
  let I := range D
  have hDom (g : K) : IsOpen (D g) := by
    have he : D g = (fun x : X => g⁻¹ • x) ⁻¹' V := by ext x; exact translated_mem_iff
    rw [he]
    exact hV.preimage (hCont _)
  have hDom₀ (g : K) : (D g).Nonempty := hV₀.image _
  have hEq {a b : K} (h : a⁻¹*b ∈ H) : D a = D b := by
    have he : translated a (translated (a⁻¹*b) V) = D b := by
      unfold translated D
      rw [Set.image_image]
      congr 1
      funext x
      change a • ((a⁻¹*b) • x) = b • x
      rw [← mul_smul,mul_inv_cancel_left]
    rw [hInv ⟨_,h⟩] at he
    exact he
  have hInt {a b : K} {x : X} (ha : x ∈ D a) (hb : x ∈ D b) : a⁻¹*b ∈ H := by
    by_contra hh
    obtain ⟨y,hy,he⟩ := hb
    have hA : a⁻¹ • x ∈ V := translated_mem_iff.mp ha
    have hB : a⁻¹ • x ∈ translated (a⁻¹*b) V := by
      refine ⟨y,hy,?_⟩
      change b • y = x at he
      change (a⁻¹*b) • y = a⁻¹ • x
      rw [mul_smul,he]
    exact disjoint_left.mp (hSep (a⁻¹*b) hh) hB hA
  have hDis : Pairwise fun x y : I => Disjoint x.val y.val := by
    rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨b,rfl⟩⟩ hn
    exact disjoint_left.mpr (fun _ ha hb => hn (Subtype.ext (hEq (hInt ha hb))))
  let : Countable I := hDis.countable_of_isOpen_disjoint
    (fun q => by obtain ⟨a,ha⟩ := q.property; exact ha ▸ hDom a)
    (fun q => by obtain ⟨a,ha⟩ := q.property; exact ha ▸ hDom₀ a)
  let pick (q : I) : K := q.property.choose
  have hp (q : I) : D (pick q) = q.val := q.property.choose_spec
  have hSurj : Function.Surjective (fun q : I × H => pick q.1 * q.2.val) := by
    intro a
    let q : I := ⟨D a,mem_range_self a⟩
    have he : D (pick q) = D a := hp q
    obtain ⟨x,hx⟩ := hDom₀ a
    have hIn : (pick q)⁻¹*a ∈ H := hInt (he.symm ▸ hx) hx
    exact ⟨(q,⟨_,hIn⟩),mul_inv_cancel_left (pick q) a⟩
  exact hSurj.countable

#print axioms orbitChart_group_countable

#print axioms orbitAtlas_measure_univ_le

#print axioms exists_orbitAtlas_measure

#print axioms orbitAtlas_measure_unique

#print axioms orbitChart_overlapMass

#print axioms orbitChart_translateCount

end WP.V5.BoundaryRelabelProposal
