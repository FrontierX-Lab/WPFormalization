import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningTrimmedPrimitiveMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningOrbitObservables
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedJointEvent

/-! Exact retained count and full planar-cap area on the original WP
space. Each measurable length-vector evaluation is invariant under
a different ordering of the complete original waist family. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal Classical

namespace WP.V5.Stage1.PruningTrimmedLengths

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.EndpointCuts WP.V5.Stage1.FermiCollar

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

private def retainedRate (b τ len mass : ℝ) : Prop :=
  0 < mass ∧ conductance len (physicalTrimmingRadius len b) / mass ≤ τ

/-- Retention tested using the complete original waist family and its
exact physical length and cap labels. -/
def retainedPruningWaists {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (b τ δ : ℝ) : Finset (H.Primitive g n X) :=
  let F := pruningWaists (H := H) X δ
  F.filter (fun γ => retainedRate b τ (H.length γ) (trimmedCapMassFromPrimitives H F b γ))

private def strictNested {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (outer inner : H.Primitive g n X) : Prop :=
  ∃ S₀ S₁, H.planarSide outer = some S₀ ∧ H.planarSide inner = some S₁ ∧ S₁ ⊂ S₀

/-- The exact number of ordered nested retained pairs. -/
def retainedPruningNestedCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (b τ δ : ℝ) : ℝ≥0∞ :=
  let E := retainedPruningWaists (H := H) X b τ δ
  ((E ×ˢ E).filter (fun ij => strictNested (H := H) ij.1 ij.2)).card

private def fullPrimitivePlanarArea {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (γ : H.Primitive g n X) : ℝ≥0∞ :=
  match H.planarSide γ with
  | none => 0
  | some S => ENNReal.ofReal (2 * Real.pi * ((S.card : ℝ) - 1))

/-- The exact sum of full areas of the retained planar caps. -/
def retainedPruningFullCapArea {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (b τ δ : ℝ) : ℝ≥0∞ :=
  ∑ γ ∈ retainedPruningWaists (H := H) X b τ δ, fullPrimitivePlanarArea (H := H) γ

private def orbitPlanarLabel {n r : ℕ} (D : MulticurveCutData n r) (i : Fin r) : Finset (Fin n) :=
  if h : ∃ S, D.PlanarSide i S then Classical.choose h else ∅

private theorem orbitPlanarLabel_spec {n r : ℕ} (D : MulticurveCutData n r)
    (i : Fin r) (h : ∃ S, D.PlanarSide i S) :
    D.PlanarSide i (orbitPlanarLabel D i) := by
  unfold orbitPlanarLabel
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private def markedCapMass {n r : ℕ} (S : Fin r → Finset (Fin n))
    (b : ℝ) (ell : Fin r → ℝ) (i : Fin r) : ℝ :=
  2 * Real.pi * ((S i).card - 1 : ℝ) - (Real.sqrt (b ^ 2 - (ell i) ^ 2) +
    2 * ∑ j ∈ Finset.univ.filter (fun j => S j ⊂ S i), Real.sqrt (b ^ 2 - (ell j) ^ 2))

private theorem continuous_markedCapMass {n r : ℕ} (S : Fin r → Finset (Fin n)) (b : ℝ)
    (i : Fin r) : Continuous (fun ell : Fin r → ℝ => markedCapMass S b ell i) := by
  unfold markedCapMass
  apply continuous_const.sub
  apply Continuous.add
  · exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply i).pow 2))
  · apply continuous_const.mul
    apply continuous_finsetSum
    intro j _
    exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply j).pow 2))

private theorem measurable_trimming_conductance (b : ℝ) :
    Measurable (fun l : ℝ => conductance l (physicalTrimmingRadius l b)) := by
  have hr : Measurable (fun l : ℝ => physicalTrimmingRadius l b) := by
    unfold physicalTrimmingRadius Real.arcosh
    fun_prop
  have hf : Continuous fullResistance := by
    have he : fullResistance = fun v : ℝ => resistancePrimitive v - resistancePrimitive (-v) :=
      funext fullResistance_eq_primitive
    rw [he]
    unfold resistancePrimitive
    fun_prop
  exact measurable_id.div (hf.measurable.comp hr)

private def markedRetained {n r : ℕ} (S : Fin r → Finset (Fin n))
    (b τ : ℝ) (ell : Fin r → ℝ) : Finset (Fin r) :=
  Finset.univ.filter (fun i => retainedRate b τ (ell i) (markedCapMass S b ell i))

private theorem markedRetained_measurableSet {n r : ℕ} (S : Fin r → Finset (Fin n))
    (b τ : ℝ) (i : Fin r) : MeasurableSet {ell : Fin r → ℝ | i ∈ markedRetained S b τ ell} := by
  have hm := (continuous_markedCapMass S b i).measurable
  have hc : Measurable (fun ell : Fin r → ℝ =>
      conductance (ell i) (physicalTrimmingRadius (ell i) b)) :=
    (measurable_trimming_conductance b).comp (measurable_pi_apply i)
  have heq : {ell : Fin r → ℝ | i ∈ markedRetained S b τ ell} =
      {ell | 0 < markedCapMass S b ell i} ∩
        {ell | conductance (ell i) (physicalTrimmingRadius (ell i) b) /
          markedCapMass S b ell i ≤ τ} := by
    ext ell
    simp only [mem_ofPred_eq, mem_inter_iff]
    unfold markedRetained
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, retainedRate]
  rw [heq]
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm).inter
    (measurableSet_le (hc.div hm) (measurable_const (a := τ)))

private def markedNestedCount {n r : ℕ} (S : Fin r → Finset (Fin n))
    (b τ : ℝ) (ell : Fin r → ℝ) : ℝ≥0∞ :=
  let E := markedRetained S b τ ell
  ((E ×ˢ E).filter (fun ij => S ij.2 ⊂ S ij.1)).card

private theorem measurable_markedNestedCount {n r : ℕ} (S : Fin r → Finset (Fin n)) (b τ : ℝ) :
    Measurable (markedNestedCount S b τ) := by
  have heq : markedNestedCount S b τ = fun ell => ∑ ij : Fin r × Fin r,
      if ij.1 ∈ markedRetained S b τ ell ∧ ij.2 ∈ markedRetained S b τ ell ∧
        S ij.2 ⊂ S ij.1 then (1 : ℝ≥0∞) else 0 := by
    funext ell
    rw [← Finset.sum_filter, Finset.sum_const]
    have hset : Finset.univ.filter (fun ij : Fin r × Fin r =>
        ij.1 ∈ markedRetained S b τ ell ∧ ij.2 ∈ markedRetained S b τ ell ∧
          S ij.2 ⊂ S ij.1) =
        ((markedRetained S b τ ell) ×ˢ (markedRetained S b τ ell)).filter
          (fun ij => S ij.2 ⊂ S ij.1) := by
      ext ij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_assoc]
    rw [hset, markedNestedCount]
    simp
  rw [heq]
  apply Finset.measurable_sum
  intro ij _
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet ({ell | ij.1 ∈ markedRetained S b τ ell} ∩
    ({ell | ij.2 ∈ markedRetained S b τ ell} ∩ {ell | S ij.2 ⊂ S ij.1}))
  exact (markedRetained_measurableSet S b τ _).inter
    ((markedRetained_measurableSet S b τ _).inter (by
      by_cases h : S ij.2 ⊂ S ij.1 <;> simp [h]))

private def markedFullCapArea {n r : ℕ} (S : Fin r → Finset (Fin n))
    (b τ : ℝ) (ell : Fin r → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ markedRetained S b τ ell, ENNReal.ofReal (2 * Real.pi * ((S i).card - 1 : ℝ))

private theorem measurable_markedFullCapArea {n r : ℕ} (S : Fin r → Finset (Fin n)) (b τ : ℝ) :
    Measurable (markedFullCapArea S b τ) := by
  have heq : markedFullCapArea S b τ = fun ell => ∑ i : Fin r,
      if i ∈ markedRetained S b τ ell then
        ENNReal.ofReal (2 * Real.pi * ((S i).card - 1 : ℝ)) else 0 := by
    funext ell
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  rw [heq]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (markedRetained_measurableSet S b τ i) measurable_const measurable_const)

variable (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

private theorem markedRetained_eq_image (hg : 1 ≤ g) {r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (b τ δ : ℝ) (hc : (pruningWaists (H := H) X δ).card = r)
    (hp : ∀ i, ∃ S, (T.cut o).PlanarSide i S) (hlen : ∀ i, H.length (f i) ≤ δ) :
    (markedRetained (orbitPlanarLabel (T.cut o)) b τ (fun i => H.length (f i))).image f =
      retainedPruningWaists (H := H) X b τ δ := by
  let S := orbitPlanarLabel (T.cut o)
  have hlabel (i : Fin r) : H.planarSide (f i) = some (S i) :=
    (T.planarSide_iff o X f ho hg i _).mpr (orbitPlanarLabel_spec _ i (hp i))
  have hf : Finset.univ.image f = pruningWaists (H := H) X δ :=
    Finset.coe_injective (complete_pruning_tuple_range T hg f ho hc hp hlen)
  have hmass (i : Fin r) :
      markedCapMass S b (fun j => H.length (f j)) i =
        trimmedCapMassFromPrimitives H (pruningWaists (H := H) X δ) b (f i) := by
    unfold markedCapMass trimmedCapMassFromPrimitives
    rw [hlabel i, ← hf]
    congr 2
    have hfilter :
        (Finset.univ.filter (fun j => S j ⊂ S i)).image f =
          (Finset.univ.image f).filter
            (fun γ => ∃ J, H.planarSide γ = some J ∧ J ⊂ S i) := by
      ext γ
      constructor
      · rintro hγ
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hγ
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ _),
          ⟨S j, hlabel j, (Finset.mem_filter.mp hj).2⟩⟩
      · rintro hγ
        obtain ⟨hγ', J, hJ, hsub⟩ := Finset.mem_filter.mp hγ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hγ'
        have he := Option.some.inj ((hlabel j).symm.trans hJ)
        exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          he.symm ▸ hsub⟩)
    rw [← hfilter, Finset.sum_image]
    exact fun j _ k _ he => T.orbit_injective o X f ho he
  ext j
  constructor
  · rintro hret
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hret
    have hwi : f i ∈ pruningWaists (H := H) X δ :=
      hf ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
    exact Finset.mem_filter.mpr ⟨hwi, by
      rw [← hmass i]
      exact (Finset.mem_filter.mp hi).2⟩
  · rintro hret
    obtain ⟨hw, h'⟩ := Finset.mem_filter.mp hret
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hf.symm ▸ hw)
    exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hmass i]
      exact h'⟩)

private theorem markedNestedCount_eq_intrinsic (hg : 1 ≤ g) {r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (b τ δ : ℝ) (hc : (pruningWaists (H := H) X δ).card = r)
    (hp : ∀ i, ∃ S, (T.cut o).PlanarSide i S) (hlen : ∀ i, H.length (f i) ≤ δ) :
    markedNestedCount (orbitPlanarLabel (T.cut o)) b τ (fun i => H.length (f i)) =
      retainedPruningNestedCount (H := H) X b τ δ := by
  let S := orbitPlanarLabel (T.cut o)
  let E := markedRetained S b τ (fun i => H.length (f i))
  have hlabel (i : Fin r) : H.planarSide (f i) = some (S i) :=
    (T.planarSide_iff o X f ho hg i _).mpr (orbitPlanarLabel_spec _ i (hp i))
  have he : E.image f = retainedPruningWaists (H := H) X b τ δ :=
    markedRetained_eq_image T hg o X f ho b τ δ hc hp hlen
  let e (ij : Fin r × Fin r) := (f ij.1, f ij.2)
  have heinj : Function.Injective e := fun x y h =>
    Prod.ext (T.orbit_injective o X f ho (congrArg Prod.fst h))
      (T.orbit_injective o X f ho (congrArg Prod.snd h))
  have hpair : ((E ×ˢ E).filter (fun ij => S ij.2 ⊂ S ij.1)).image e =
      ((E.image f ×ˢ E.image f).filter (fun ij => strictNested (H := H) ij.1 ij.2)) := by
    ext ij
    constructor
    · rintro hh
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hx
      obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem f h₀, Finset.mem_image_of_mem f h₁⟩,
        ⟨S x.1, S x.2, hlabel x.1, hlabel x.2, hsub⟩⟩
    · rintro hh
      obtain ⟨hprod, J₀, J₁, h₀, h₁, hsub⟩ := Finset.mem_filter.mp hh
      obtain ⟨hm₀, hm₁⟩ := Finset.mem_product.mp hprod
      obtain ⟨j₀, hmem₀, he₀⟩ := Finset.mem_image.mp hm₀
      obtain ⟨j₁, hmem₁, he₁⟩ := Finset.mem_image.mp hm₁
      rw [← he₀, hlabel] at h₀
      rw [← he₁, hlabel] at h₁
      have hss : S j₁ ⊂ S j₀ := Option.some.inj h₀ ▸ Option.some.inj h₁ ▸ hsub
      exact Finset.mem_image.mpr ⟨(j₀, j₁), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmem₀, hmem₁⟩, hss⟩, Prod.ext he₀ he₁⟩
  change (((E ×ˢ E).filter (fun ij => S ij.2 ⊂ S ij.1)).card : ℝ≥0∞) = _
  unfold retainedPruningNestedCount
  dsimp only
  rw [← he, ← hpair, Finset.card_image_of_injective _ heinj]

private theorem markedFullCapArea_eq_intrinsic (hg : 1 ≤ g) {r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
    (b τ δ : ℝ) (hc : (pruningWaists (H := H) X δ).card = r)
    (hp : ∀ i, ∃ S, (T.cut o).PlanarSide i S) (hlen : ∀ i, H.length (f i) ≤ δ) :
    markedFullCapArea (orbitPlanarLabel (T.cut o)) b τ (fun i => H.length (f i)) =
      retainedPruningFullCapArea (H := H) X b τ δ := by
  let S := orbitPlanarLabel (T.cut o)
  let E := markedRetained S b τ (fun i => H.length (f i))
  have hlabel (i : Fin r) : H.planarSide (f i) = some (S i) :=
    (T.planarSide_iff o X f ho hg i _).mpr (orbitPlanarLabel_spec _ i (hp i))
  have he : E.image f = retainedPruningWaists (H := H) X b τ δ :=
    markedRetained_eq_image T hg o X f ho b τ δ hc hp hlen
  change (∑ i ∈ E, ENNReal.ofReal (2 * Real.pi * ((S i).card - 1 : ℝ))) = _
  unfold retainedPruningFullCapArea
  rw [← he, Finset.sum_image (fun a _ c _ heq => T.orbit_injective o X f ho heq)]
  apply Finset.sum_congr rfl
  intro i _
  rw [fullPrimitivePlanarArea, hlabel]

/-- A length observable which is orbit-independent on every complete
tuple agrees with its Borel orbit supremum. -/
private theorem completeOrbitSup_eq_intrinsic (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (hg : 1 ≤ g) (δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (value : ∀ {r}, T.Orbit g n r → (Fin r → ℝ) → ℝ≥0∞)
    (intrinsic : G.Moduli g n (fun _ => 0) → ℝ≥0∞)
    (heq : ∀ {r} (o : T.Orbit g n r) (X) (f : Fin r → H.Primitive g n X),
      T.orbitMem o X f →
      (pruningWaists (H := H) X δ).card = r →
      (∀ i, ∃ S, (T.cut o).PlanarSide i S) → (∀ i, H.length (f i) ≤ δ) →
      value o (fun i => H.length (f i)) = intrinsic X) :
    completePruningOrbitSup T δ value = intrinsic := by
  funext X
  apply le_antisymm
  · unfold completePruningOrbitSup
    apply iSup_le
    intro r
    apply iSup_le
    intro o
    apply iSup_le
    intro f
    split
    next h => exact (heq o X f.val f.property h.1 h.2.1 h.2.2).le
    next _ => exact zero_le
  · obtain ⟨r, f, o, ho, root, hf, _, hside, _, _⟩ :=
      pruning_cut_has_genus_root A T AC Cuts C X hg hδ
    have hF : pruningWaists (H := H) X δ = Finset.univ.image f := by
      ext γ
      simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using hf γ
    have hc : (pruningWaists (H := H) X δ).card = r := by
      rw [hF, Finset.card_image_of_injective _ (T.orbit_injective o X f ho),
        Finset.card_univ, Fintype.card_fin]
    have hp (i : Fin r) : ∃ S, (T.cut o).PlanarSide i S := by
      obtain ⟨U, hU, hgen, _⟩ := hside i
      exact ⟨(T.cut o).cuspSet U, U, hU, hgen, rfl⟩
    have hlen (i : Fin r) : H.length (f i) ≤ δ :=
      (mem_pruningWaists.mp ((hf _).mpr (mem_range_self _))).1
    have hv := heq o X f ho hc hp hlen
    rw [← hv]
    unfold completePruningOrbitSup
    refine le_iSup_of_le r (le_iSup_of_le o (le_iSup_of_le ⟨f, ho⟩ ?_))
    rw [ite_eq_left ⟨hc, hp, hlen⟩]

theorem measurable_retainedPruningNestedCount (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hg : 1 ≤ g) (b τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      retainedPruningNestedCount (H := H) X b τ δ) := by
  let value {r} (o : T.Orbit g n r) :=
    markedNestedCount (orbitPlanarLabel (T.cut o)) b τ
  rw [← completeOrbitSup_eq_intrinsic T A AC Cuts C hg δ hδ value _
    (fun o X f ho hc hp hlen => markedNestedCount_eq_intrinsic T hg o X f ho b τ δ hc hp hlen)]
  exact measurable_completePruningOrbitSup T MI δ value
    (fun _ => measurable_markedNestedCount _ b τ)

theorem measurable_retainedPruningFullCapArea (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hg : 1 ≤ g) (b τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      retainedPruningFullCapArea (H := H) X b τ δ) := by
  let value {r} (o : T.Orbit g n r) :=
    markedFullCapArea (orbitPlanarLabel (T.cut o)) b τ
  rw [← completeOrbitSup_eq_intrinsic T A AC Cuts C hg δ hδ value _
    (fun o X f ho hc hp hlen => markedFullCapArea_eq_intrinsic T hg o X f ho b τ δ hc hp hlen)]
  exact measurable_completePruningOrbitSup T MI δ value
    (fun _ => measurable_markedFullCapArea _ b τ)

section ExpectationBounds

open WP.Critical WP.RandomGeometry WP.V5.DenseGeometry WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.Stage1.PruningRetainedArea WP.V5.Stage1.RetainedCapBudget

private theorem retainedPruningWaist_eligible (X : G.Moduli g n (fun _ => 0))
    (b τ δ : ℝ) (hδ : δ ≤ b / 4) (γ : H.Primitive g n X)
    (hγ : γ ∈ retainedPruningWaists (H := H) X b τ δ) :
    ∃ S : Finset (Fin n), H.planarSide γ = some S ∧ H.length γ ≤ δ ∧
      H.length γ ≤ physicalP * τ * ((S.card : ℝ) - 1) := by
  let F := pruningWaists (H := H) X δ
  let W := trimmedCapMassFromPrimitives H F b γ
  obtain ⟨hF, hrate⟩ := Finset.mem_filter.mp hγ
  obtain ⟨hlen, S, hS⟩ := mem_pruningWaists.mp hF
  have hcap : W ≤ 2 * Real.pi * ((S.card : ℝ) - 1) := by
    dsimp only [W, trimmedCapMassFromPrimitives]
    rw [hS]
    exact sub_le_self _ (by positivity)
  exact ⟨S, hS, hlen, physical_retained_waist_bound _ δ b W τ _
    (H.length_pos _) hlen hδ hrate.1 hcap hrate.2⟩

/-- The actual recorded count is dominated by the original WP eligible-pair sum. -/
theorem retainedPruningNestedCount_le_pair_statistic (C : CollarGeometry G H T) (hg : 17 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (b τ δ : ℝ)
    (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1) :
    retainedPruningNestedCount (H := H) X b τ δ ≤ allRetainedPairStatistic T τ δ X := by
  unfold retainedPruningNestedCount
  apply eligible_nested_pairs_card_le_statistic T C hg X τ δ hcollar
  intro ij hij
  obtain ⟨hpairs, J₀, J₁, hj₀, hj₁, hj⟩ := Finset.mem_filter.mp hij
  obtain ⟨h₀, h₁⟩ := Finset.mem_product.mp hpairs
  obtain ⟨S₀, hs₀, hl₀, he₀⟩ := retainedPruningWaist_eligible X b τ δ hδ ij.1 h₀
  obtain ⟨S₁, hs₁, hl₁, he₁⟩ := retainedPruningWaist_eligible X b τ δ hδ ij.2 h₁
  have hS₀ := Option.some.inj (hs₀.symm.trans hj₀)
  have hS₁ := Option.some.inj (hs₁.symm.trans hj₁)
  exact ⟨S₀, S₁, hs₀, hs₁, hS₀.symm ▸ hS₁.symm ▸ hj, hl₀, hl₁, he₀, he₁⟩

/-- The actual retained full areas are dominated by the original
short-eligible area on the same moduli space. -/
theorem retainedPruningFullCapArea_le_eligible (X : G.Moduli g n (fun _ => 0))
    (b τ δ : ℝ) (hδ : δ ≤ b / 4) :
    retainedPruningFullCapArea (H := H) X b τ δ ≤
      ENNReal.ofReal (shortEligibleCapArea H X τ δ) := by
  let E := retainedPruningWaists (H := H) X b τ δ
  have he (γ : H.Primitive g n X) (hγ : γ ∈ E) :
      IsPlanarPrimitive H γ ∧ H.length γ ≤ δ ∧
        H.length γ ≤ physicalP * τ * ((planarPrimitiveCuspType H γ : ℝ) - 1) := by
    obtain ⟨S, hS, hl, hmem⟩ := retainedPruningWaist_eligible X b τ δ hδ γ hγ
    rw [planarPrimitiveCuspType_of_side H γ S hS]
    exact ⟨⟨S, hS⟩, hl, hmem⟩
  have hpos (γ : H.Primitive g n X) (hγ : γ ∈ E) :
      0 ≤ 2 * Real.pi * ((planarPrimitiveCuspType H γ : ℝ) - 1) := by
    obtain ⟨S, hS⟩ := (he γ hγ).1
    have hs : (2 : ℝ) ≤ S.card := by exact_mod_cast H.planar_stable γ S hS
    rw [planarPrimitiveCuspType_of_side H γ S hS]
    exact mul_nonneg (by positivity) (by linarith only [hs])
  have harea (γ : H.Primitive g n X) (hγ : γ ∈ E) :
      fullPrimitivePlanarArea (H := H) γ =
        ENNReal.ofReal (2 * Real.pi * ((planarPrimitiveCuspType H γ : ℝ) - 1)) := by
    obtain ⟨S, hS⟩ := (he γ hγ).1
    rw [fullPrimitivePlanarArea, hS, planarPrimitiveCuspType_of_side H γ S hS]
  change (∑ γ ∈ E, fullPrimitivePlanarArea γ) ≤ _
  rw [Finset.sum_congr rfl harea, ← ENNReal.ofReal_sum_of_nonneg hpos, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (selected_short_eligible_waist_area_le H X τ δ E he)

/-- Both expectations in Q.6 are on the original WP measure and use the
Borel actual observables. Their scales follow from the proved majorants. -/
theorem retainedPruning_expectations_le_majorants (C : CollarGeometry G H T) (hg : 17 ≤ g)
    (b τ δ : ℝ) (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1) :
    (∫⁻ X, retainedPruningNestedCount (H := H) X b τ δ ∂wpProbability G g n) ≤
      (∫⁻ X, allRetainedPairStatistic T τ δ X ∂wpProbability G g n) ∧
    (∫⁻ X, retainedPruningFullCapArea (H := H) X b τ δ ∂wpProbability G g n) ≤
      (∫⁻ X : G.Moduli g n (fun _ => 0), ENNReal.ofReal (shortEligibleCapArea H X τ δ)
        ∂wpProbability G g n) :=
  ⟨lintegral_mono (fun X => retainedPruningNestedCount_le_pair_statistic T C hg
    X b τ δ hδ hcollar),
    lintegral_mono (fun X => retainedPruningFullCapArea_le_eligible X b τ δ hδ)⟩

open Filter WP.V5.DenseScales
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.EndpointWaists

/-- The two exact Q.6 expectations at the paper's logarithmic cutoffs. -/
theorem dense_retained_pruning_expectations_paper_scale_uniform
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g : ℕ in atTop,
      let L := Real.log ((n g : ℝ) + 2)
      let R := L ^ 2
      let b := (Real.sqrt L)⁻¹
      let τ := R / denseS P g (n g)
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        retainedPruningNestedCount (H := H) X b τ L⁻¹ ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (K * denseEta g (n g) * R ^ 4) ∧
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        retainedPruningFullCapArea (H := H) X b τ L⁻¹ ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (K * R ^ 2 / denseEpsilon g (n g)) := by
  obtain ⟨Ccount, hc, hCount⟩ := actual_retained_pair_mean_paper_scale_uniform T MI
  obtain ⟨Carea, _, hArea⟩ := dense_short_eligible_cap_area_mean_le H T MI
  obtain ⟨_, _, _, _, hScale⟩ := dense_retained_pair_scale_bounds_uniform P
  let K := max Ccount Carea
  refine ⟨K, hc.trans_le (le_max_left _ _), ?_⟩
  intro n hn
  have hL : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
      (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
  filter_upwards [hCount n hn, hArea n hn, eventually_pruning_trim_bounds n hn,
    eventually_ge_atTop (17 : ℕ), hL.eventually_ge_atTop 1, hScale n hn]
    with g hCount hArea htrim hg hL hparams
  let L := Real.log ((n g : ℝ) + 2)
  let R := L ^ 2
  let b := (Real.sqrt L)⁻¹
  let τ := R / denseS P g (n g)
  obtain ⟨_, _, _, hδ, hcollar⟩ := htrim
  have hδ₀ : 0 ≤ L⁻¹ := inv_nonneg.mpr (zero_le_one.trans hL)
  have hδ₁ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  obtain ⟨hcount, harea⟩ := retainedPruning_expectations_le_majorants T (n := n g) C hg
    b τ L⁻¹ hδ hcollar
  have hε := hparams.1
  have hη : 0 ≤ denseEta g (n g) := by
    unfold denseEta
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hε.le _))
  refine ⟨(hcount.trans (hCount R L⁻¹ (sq_nonneg L) hδ₀ hδ₁)).trans ?_, harea.trans ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hη) (pow_nonneg (sq_nonneg L) _))
  · rw [← ofReal_integral_eq_lintegral_ofReal
      (shortEligibleCapArea_integrable H T MI (by omega : 2 ≤ g) τ L⁻¹)
      (Filter.Eventually.of_forall (fun X => shortEligibleCapArea_nonneg H X τ L⁻¹))]
    exact ENNReal.ofReal_le_ofReal (hArea.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (sq_nonneg L) _)) hε.le))

theorem dense_retained_pruning_expectations_paper_scale
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ Ccount Carea : ℝ, 0 < Ccount ∧ 0 < Carea ∧ ∀ᶠ g : ℕ in atTop,
      let L := Real.log ((n g : ℝ) + 2)
      let R := L ^ 2
      let b := (Real.sqrt L)⁻¹
      let τ := R / denseS P g (n g)
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        retainedPruningNestedCount (H := H) X b τ L⁻¹ ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (Ccount * denseEta g (n g) * R ^ 4) ∧
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        retainedPruningFullCapArea (H := H) X b τ L⁻¹ ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (Carea * R ^ 2 / denseEpsilon g (n g)) := by
  obtain ⟨K, hK, h⟩ := dense_retained_pruning_expectations_paper_scale_uniform T C MI
  exact ⟨K, K, hK, hK, h n hn⟩

end ExpectationBounds

section OriginalCut

open scoped UpperHalfPlane MatrixGroups
open WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.SourceBranchArea
open WP.V5.Stage1.RootLeafIsolation

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance originalObservableDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance originalObservableFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- The actual physical retained edges in the original layout are precisely
the intrinsic retained primitives. -/
theorem original_retained_waists_eq_intrinsic
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hgen : ∀ i, (T.cut o).SideGenus (U i) 0)
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ U i)
    (hlabel : ∀ i, H.planarSide (κ i) = some ((T.cut o).cuspSet (U i)))
    (b τ δ : ℝ) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ j, H.length (κ j) < b)
    (hf : Finset.univ.image κ = pruningWaists (H := H) X δ) :
    (retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ).image κ =
      retainedPruningWaists (H := H) X b τ δ := by
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  have hmass (i : Fin k) : nativeSideMass A T AC o X κ l p (U i) K =
      trimmedCapMassFromPrimitives H (pruningWaists (H := H) X δ) b (κ i) := by
    rw [← hf]
    exact original_native_planar_trimmed_branch_mass_eq_primitives A T AC Cuts o X κ hκ l
      p hp hY U hside hgen root hroot hlabel b hsmall hlen i
  have hmem (i : Fin k) : i ∈ E ↔
      retainedRate b τ (H.length (κ i))
        (trimmedCapMassFromPrimitives H (pruningWaists (H := H) X δ) b (κ i)) := by
    simp only [E, retainedSourceEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      retainedRate, hmass i]
  ext c
  constructor
  · rintro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have hw : κ i ∈ pruningWaists (H := H) X δ :=
      hf ▸ Finset.mem_image_of_mem κ (Finset.mem_univ _)
    exact Finset.mem_filter.mpr ⟨hw, (hmem i).mp hi⟩
  · rintro h
    obtain ⟨hw, hi⟩ := Finset.mem_filter.mp h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hf.symm ▸ hw)
    exact Finset.mem_image_of_mem κ ((hmem i).mpr hi)

/-- The exact Borel observables are the original count and the original full
cap area sum, for every native lift of the complete cut. -/
theorem original_retained_observables_eq_intrinsic (hg : 1 ≤ g)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hgen : ∀ i, (T.cut o).SideGenus (U i) 0)
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ U i)
    (hlabel : ∀ i, H.planarSide (κ i) = some ((T.cut o).cuspSet (U i)))
    (b τ δ : ℝ) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ j, H.length (κ j) < b)
    (hf : Finset.univ.image κ = pruningWaists (H := H) X δ) :
    let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
    (((E ×ˢ E).filter (fun ij => U ij.2 ⊂ U ij.1)).card : ℝ≥0∞) =
      retainedPruningNestedCount (H := H) X b τ δ ∧
    (∑ e ∈ E, ∑ c ∈ U e, canonicalArea (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) univ) = retainedPruningFullCapArea (H := H) X b τ δ := by
  dsimp only
  let E := retainedSourceEdges A T AC o X κ l p U (actualTrimmedAmbient l.group F b) b τ
  let S := orbitPlanarLabel (T.cut o)
  have hcard : (pruningWaists (H := H) X δ).card = k := by
    rw [← hf, Finset.card_image_of_injective _ (T.orbit_injective o X κ hκ),
      Finset.card_univ, Fintype.card_fin]
  have hP (i : Fin k) : ∃ J, (T.cut o).PlanarSide i J :=
    ⟨(T.cut o).cuspSet (U i), U i, hside i, hgen i, rfl⟩
  have hδ (i : Fin k) : H.length (κ i) ≤ δ :=
    (mem_pruningWaists.mp (hf ▸ Finset.mem_image_of_mem κ (Finset.mem_univ _))).1
  have hmark (i : Fin k) : S i = (T.cut o).cuspSet (U i) :=
    Option.some.inj (((T.planarSide_iff o X κ hκ hg i _).mpr
      (orbitPlanarLabel_spec _ i (hP i))).symm.trans (hlabel i))
  have heq : markedRetained S b τ (fun i => H.length (κ i)) = E :=
    (Finset.image_injective (T.orbit_injective o X κ hκ))
      ((markedRetained_eq_image T hg o X κ hκ b τ δ hcard hP hδ).trans
        ((original_retained_waists_eq_intrinsic T A AC Cuts o X κ hκ l
          p hp hY U hside hgen root hroot hlabel b τ δ hsmall hlen hf).symm))
  have hsub (i j : Fin k) : U i ⊂ U j ↔ S i ⊂ S j := by
    rw [hmark i, hmark j]
    constructor
    · exact strict_cusp_subset_of_planar_side_subset (T.cut o) (T.cut_stable o) i j _ _
        (hside i) (hgen i) (hside j) (hgen j)
    · intro hh
      have hne : i ≠ j := fun h => (Finset.ssubset_iff_subset_ne.mp hh).2 (congrArg
        (fun x => (T.cut o).cuspSet (U x)) h)
      have hi := (internal_edge_iff_strict_nested_cusps (T.cut o) U hside hgen
        (T.cut_stable o) root hroot i j).mpr hh
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨side_subset_of_internal_edge (T.cut o) root i j _ _ (hside i) (hside j)
          (hroot i) (hroot j) hi, distinct_sides_ne (T.cut o) i j _ _ (hside i) (hside j) hne⟩
  constructor
  · calc
      _ = markedNestedCount S b τ (fun i => H.length (κ i)) := by
        unfold markedNestedCount
        dsimp only
        rw [heq]
        simp only [hsub]
        rfl
      _ = _ := markedNestedCount_eq_intrinsic T hg o X κ hκ b τ δ hcard hP hδ
  · calc
      _ = markedFullCapArea S b τ (fun i => H.length (κ i)) := by
        unfold markedFullCapArea
        rw [heq]
        apply Finset.sum_congr rfl
        intro i _
        rw [hmark i]
        exact (original_native_planar_branch_area A T AC Cuts o X κ hκ l
          p hp hY i (U i) (hside i) (hgen i)).1
      _ = _ := markedFullCapArea_eq_intrinsic T hg o X κ hκ b τ δ hcard hP hδ

end OriginalCut

end WP.V5.Stage1.PruningTrimmedLengths
