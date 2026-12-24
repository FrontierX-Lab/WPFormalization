import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningDevelopedRegions

/-! The geometric signs for all the actual folds of a finite degree-one
opening. The target matrix is the new pairing, and all other folds are
the literal elements of the common old developed atlas. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.V5.CuspOpening SideDevelopment

/-- The actual terminal vertices, including the distinguished target. -/
abbrev OpeningFoldIndex (t : FiniteTree) :=
  {v : Vertex (.inl t) // IsLeaf (.inl t) v}

/-- The normalized degree-one glue replaces only the target generator. -/
def openingFoldGenerator {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (v : OpeningFoldIndex t) : PSL2 :=
  if v.val = rootVertex _ then QuotientGroup.mk (openingMatrix d) else foldGenerator D v.val

private def foldSide (s : Bool) : Fin 3 := if s then 1 else 2

private theorem foldSide_ne_zero (s : Bool) : foldSide s ≠ 0 := by cases s <;> decide

private theorem foldSide_injective : Function.Injective foldSide := by
  intro s t h
  cases s <;> cases t <;> simp_all [foldSide]

private def leftOpeningExterior (d : ℝ) : Set ℍ :=
  {z | d*(z.re^2+z.im^2)+z.re < 0}

/-- The two geometric exterior domains of each literal new fold
pairing. The other folds retain their actual old exteriors. -/
def openingFoldExterior {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (v : OpeningFoldIndex t) (s : Bool) : Set ℍ :=
  if v.val = rootVertex _ then
    if s then {z | 1 < z.re} else leftOpeningExterior d
  else (fun z : ℍ => D.chart v.val • z) '' developedSideExterior (foldSide s)

private theorem developed_side_rail_sign (s : Bool) (z : ℍ) :
    z ∈ developedSideExterior (foldSide s) ↔ if s then 1 < z.re else z.re < 0 := by
  rw [developed_side_exterior_iff]
  cases s <;> norm_num [foldSide]

private theorem map_old_chart_open (g : PSL2) (U : Set ℍ) (hU : IsOpen U) :
    IsOpen ((fun z : ℍ => g • z) '' U) :=
  (Homeomorph.smul g).isOpenMap _ hU

/-- Openness of the actual two exteriors for every paired side. -/
theorem isOpen_openingFoldExterior {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (v : OpeningFoldIndex t) (s : Bool) : IsOpen (openingFoldExterior D d v s) := by
  unfold openingFoldExterior
  split_ifs with h hs
  · exact isOpen_lt continuous_const UpperHalfPlane.continuous_re
  · unfold leftOpeningExterior
    exact isOpen_lt (by fun_prop) continuous_const
  · apply map_old_chart_open _ _
    unfold developedSideExterior
    exact isOpen_lt (by fun_prop) continuous_const

private theorem left_exterior_real_neg {d : ℝ} (hd : 0 ≤ d) {z : ℍ}
    (hz : z ∈ leftOpeningExterior d) : z.re < 0 :=
  (le_add_of_nonneg_left (mul_nonneg hd (by positivity))).trans_lt hz

private theorem old_nonroot_address {c : Code} {v : Vertex c} (hv : v ≠ rootVertex c) :
    ∃ (p : List Bool) (hp : ValidAddress c p), v = addressVertex c p hp := by
  rcases v with ⟨p,hp⟩
  cases p with
  | none => exact (hv rfl).elim
  | some p => exact ⟨p,hp,rfl⟩

private theorem opening_root_vs_other_exteriors {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) {v w : OpeningFoldIndex t} (hv : v.val = rootVertex _)
    (hw : w.val ≠ rootVertex _) (s r : Bool) :
    Disjoint (openingFoldExterior D d v s) (openingFoldExterior D d w r) := by
  rw [openingFoldExterior,ite_eq_left hv,openingFoldExterior,ite_eq_right hw]
  obtain ⟨p,hp,h⟩ := old_nonroot_address hw
  rw [h]
  apply disjoint_left.mpr
  rintro z hz ⟨q,hq,rfl⟩
  obtain ⟨_,hL,hR⟩ := actual_developed_nonroot_fold_between_target_sides D p hp
    (foldSide_ne_zero r) hq
  cases s
  · exact not_lt_of_ge hL.le (left_exterior_real_neg hd (by simpa only [Bool.false_eq_true,ite_false] using hz))
  · exact not_lt_of_ge hR.le (by simpa using hz)

private theorem distinct_leaf_opening_exteriors {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) {v w : OpeningFoldIndex t} (hvw : v ≠ w) (s r : Bool) :
    Disjoint (openingFoldExterior D d v s) (openingFoldExterior D d w r) := by
  by_cases hv : v.val = rootVertex _
  · exact opening_root_vs_other_exteriors D hd hv (fun hw => hvw (Subtype.ext (hv.trans hw.symm))) s r
  by_cases hw : w.val = rootVertex _
  · exact (opening_root_vs_other_exteriors D hd hw hv r s).symm
  rw [openingFoldExterior,ite_eq_right hv,openingFoldExterior,ite_eq_right hw]
  obtain ⟨p,hp,hP⟩ := old_nonroot_address hv
  obtain ⟨q,hq,hQ⟩ := old_nonroot_address hw
  rw [hP,hQ]
  have hpq : p ≠ q := by
    rintro rfl
    exact hvw (Subtype.ext (hP.trans hQ.symm))
  exact actual_developed_distinct_fold_exteriors_disjoint t D p q hp hq
    (hP ▸ v.property) (hQ ▸ w.property) hpq (foldSide_ne_zero s) (foldSide_ne_zero r)

/-- The exteriors of all distinct signed fold letters in the opened
atlas are disjoint. The isolated same-leaf cases use its actual sides. -/
theorem pairwise_openingFoldExterior {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) :
    Pairwise (fun (p q : OpeningFoldIndex t × Bool) =>
      Disjoint (openingFoldExterior D d p.1 p.2) (openingFoldExterior D d q.1 q.2)) := by
  rintro ⟨v,s⟩ ⟨w,r⟩ h
  by_cases hvw : v = w
  · subst w
    have hsr : s ≠ r := fun he => h (Prod.ext rfl he)
    by_cases hv : v.val = rootVertex _
    · have aux : Disjoint (leftOpeningExterior d) {z : ℍ | 1 < z.re} := by
        apply disjoint_left.mpr
        intro z hL hR
        have h := left_exterior_real_neg hd hL
        change 1 < z.re at hR
        linarith only [h,hR]
      simp only [openingFoldExterior,ite_eq_left hv]
      cases s <;> cases r <;> simp_all [aux.symm]
    · simp only [openingFoldExterior,ite_eq_right hv]
      apply disjoint_left.mpr
      rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
      have he : x = y := (MulAction.injective (D.chart v.val)) (hxz.trans hyz.symm)
      subst y
      have hI := developed_exterior_inside_other_side (fun h => hsr (foldSide_injective h)) hx
      exact not_lt_of_ge
        (le_of_lt (show 0 < ((sideFrame (foldSide r))⁻¹ • x).re from hI)) hy
  · exact distinct_leaf_opening_exteriors D hd hvw s r

private theorem smul_re_open (A : PSL2) : IsOpenMap (fun z : ℍ => (A • z).re) :=
  UpperHalfPlane.isOpenMap_re.comp (Homeomorph.smul A).isOpenMap

private theorem strict_of_open_le {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℝ}
    (hf : IsOpenMap f) {z : ℍ} (hz : z ∈ U) {a : ℝ} (h : ∀ w ∈ U, f w ≤ a) :
    f z < a := by
  have hSub : f '' U ⊆ Iic a := by
    rintro _ ⟨w,hw,rfl⟩
    exact h w hw
  have hI := (interior_maximal hSub (hf _ hU)) (mem_image_of_mem _ hz)
  simpa only [interior_Iic,mem_Iio] using hI

private theorem strict_of_open_ge {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℝ}
    (hf : IsOpenMap f) {z : ℍ} (hz : z ∈ U) {a : ℝ} (h : ∀ w ∈ U, a ≤ f w) :
    a < f z := by
  have hSub : f '' U ⊆ Ici a := by
    rintro _ ⟨w,hw,rfl⟩
    exact h w hw
  have hI := (interior_maximal hSub (hf _ hU)) (mem_image_of_mem _ hz)
  simpa only [interior_Ici,mem_Ioi] using hI

private theorem mem_openingFoldExterior_nonroot {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (hv : v.val ≠ rootVertex _) (s : Bool) (z : ℍ) :
    z ∈ openingFoldExterior D d v s ↔
      if s then 1 < ((D.chart v.val)⁻¹ • z).re else ((D.chart v.val)⁻¹ • z).re < 0 := by
  rw [openingFoldExterior,ite_eq_right hv,←developed_side_rail_sign]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rwa [inv_smul_smul]
  · exact fun h => ⟨(D.chart v.val)⁻¹ • z,h,smul_inv_smul _ _⟩

private theorem old_fold_translation_real (z : ℍ) : (leafTranslation • z).re = z.re+1 := by
  have h : ((leafTranslation • z : ℍ):ℂ) = (z:ℂ)+1 := by
    rw [leafTranslation,WP.V5.Local.Representation.mk_smul,UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [leafTranslationSL]
  simpa only [Complex.add_re,Complex.one_re,UpperHalfPlane.coe_re] using congrArg Complex.re h

/-- The signed letter of the actual expanded fold group. -/
def openingFoldLetter {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (p : OpeningFoldIndex t × Bool) : PSL2 :=
  if p.2 then openingFoldGenerator D d p.1 else (openingFoldGenerator D d p.1)⁻¹

private theorem opening_nonroot_letter_in_frame {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (hv : v.val ≠ rootVertex _) (s : Bool) (z : ℍ) :
    (D.chart v.val)⁻¹ • (openingFoldLetter D d (v,s) • z) =
      (if s then leafTranslation else leafTranslation⁻¹) • ((D.chart v.val)⁻¹ • z) := by
  rw [openingFoldLetter,openingFoldGenerator,ite_eq_right hv,←mul_smul]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte,foldGenerator,←mul_smul]
  all_goals congr 1
  all_goals group

/-- Each literal signed fold sends every open set avoiding the opposite
exterior into its own open exterior. This strict statement includes the
target curved side and all the other original paired sides. -/
theorem opening_fold_letter_moves_open_set {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (s : Bool)
    {U : Set ℍ} (hU : IsOpen U) {z : ℍ} (hz : z ∈ U)
    (hDis : Disjoint U (openingFoldExterior D d v (!s))) :
    openingFoldLetter D d (v,s) • z ∈ openingFoldExterior D d v s := by
  by_cases hv : v.val = rootVertex _
  · cases s
    · have hWeak (w : ℍ) (hw : w ∈ U) : w.re ≤ 1 := not_lt.mp fun h =>
        disjoint_left.mp hDis hw (by simpa [openingFoldExterior,hv] using h)
      have h := strict_of_open_le hU UpperHalfPlane.isOpenMap_re hz hWeak
      simp only [openingFoldLetter,openingFoldGenerator,openingFoldExterior,ite_eq_left hv,
        Bool.false_eq_true,ite_false]
      rw [←QuotientGroup.mk_inv]
      apply (opening_matrix_strict_left_side d ((openingMatrix d)⁻¹ • z)).mp
      rwa [smul_inv_smul]
    · let T : PSL2 := QuotientGroup.mk (openingMatrix d)
      have hWeak (w : ℍ) (hw : w ∈ U) : 1 ≤ (T • w).re := not_lt.mp fun h =>
        disjoint_left.mp hDis hw (by
          simp [openingFoldExterior,hv,leftOpeningExterior]
          exact (opening_matrix_strict_left_side d w).mp h)
      have h := strict_of_open_ge hU (smul_re_open T) hz hWeak
      simpa [openingFoldLetter,openingFoldGenerator,openingFoldExterior,hv,T] using h
  · let A := D.chart v.val
    let w := A⁻¹ • z
    rw [mem_openingFoldExterior_nonroot D d v hv,opening_nonroot_letter_in_frame D d v hv s]
    cases s
    · have hWeak (p : ℍ) (hp : p ∈ U) : (A⁻¹ • p).re ≤ 1 := not_lt.mp fun h =>
        disjoint_left.mp hDis hp ((mem_openingFoldExterior_nonroot D d v hv true p).mpr (by simpa using h))
      have h := strict_of_open_le hU (smul_re_open A⁻¹) hz hWeak
      have hShift := old_fold_translation_real (leafTranslation⁻¹ • w)
      rw [smul_inv_smul] at hShift
      change (leafTranslation⁻¹ • w).re < 0
      linarith only [hShift,show w.re < 1 from h]
    · have hWeak (p : ℍ) (hp : p ∈ U) : 0 ≤ (A⁻¹ • p).re := not_lt.mp fun h =>
        disjoint_left.mp hDis hp ((mem_openingFoldExterior_nonroot D d v hv false p).mpr (by simpa using h))
      have h := strict_of_open_ge hU (smul_re_open A⁻¹) hz hWeak
      change 1 < (leafTranslation • w).re
      rw [old_fold_translation_real]
      linarith only [show 0 < w.re from h]


private theorem closure_exterior_nonroot_mem_iff {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (hv : v.val ≠ rootVertex _) (s : Bool) (z : ℍ) :
    z ∈ closure (openingFoldExterior D d v s) ↔
      if s then 1 ≤ ((D.chart v.val)⁻¹ • z).re else ((D.chart v.val)⁻¹ • z).re ≤ 0 := by
  let f : ℍ → ℝ := fun w => ((D.chart v.val)⁻¹ • w).re
  have hC : Continuous f := UpperHalfPlane.continuous_re.comp (continuous_const_smul _)
  have hO : IsOpenMap f := smul_re_open _
  cases s
  · have hE : openingFoldExterior D d v false = f ⁻¹' Iio 0 := by
      ext w
      exact mem_openingFoldExterior_nonroot D d v hv false w
    rw [hE,←hO.preimage_closure_eq_closure_preimage hC,closure_Iio]
    rfl
  · have hE : openingFoldExterior D d v true = f ⁻¹' Ioi 1 := by
      ext w
      exact mem_openingFoldExterior_nonroot D d v hv true w
    rw [hE,←hO.preimage_closure_eq_closure_preimage hC,closure_Ioi]
    rfl

/-- The actual paired letter takes the open half-plane opposite the
original exterior onto the other open exterior. The closure accounts
for the paired geodesic itself. -/
theorem opening_fold_exterior_pairing_mem_complement {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (s : Bool) (z : ℍ) :
    openingFoldLetter D d (v,!s) • z ∈ openingFoldExterior D d v (!s) ↔
      z ∉ closure (openingFoldExterior D d v s) := by
  by_cases hv : v.val = rootVertex _
  · cases s
    · let A := openingMatrix d
      let f : ℍ → ℝ := fun w => (A • w).re
      have hC : Continuous f := UpperHalfPlane.continuous_re.comp (continuous_const_smul _)
      have hO : IsOpenMap f := UpperHalfPlane.isOpenMap_re.comp (Homeomorph.smul A).isOpenMap
      have hE : openingFoldExterior D d v false = f ⁻¹' Iio 1 := by
        ext w
        rw [openingFoldExterior,ite_eq_left hv]
        exact (opening_matrix_strict_left_side d w).symm
      change openingFoldLetter D d (v,true) • z ∈ openingFoldExterior D d v true ↔
        z ∉ closure (openingFoldExterior D d v false)
      rw [hE,←hO.preimage_closure_eq_closure_preimage hC,closure_Iio]
      simp only [openingFoldLetter,openingFoldGenerator,openingFoldExterior,ite_eq_left hv,ite_true,mk_smul]
      change 1 < f z ↔ ¬ f z ≤ 1
      exact not_le.symm
    · have hE : openingFoldExterior D d v true = UpperHalfPlane.re ⁻¹' Ioi 1 := by
        rw [openingFoldExterior,ite_eq_left hv]
        rfl
      change openingFoldLetter D d (v,false) • z ∈ openingFoldExterior D d v false ↔
        z ∉ closure (openingFoldExterior D d v true)
      rw [hE,←UpperHalfPlane.isOpenMap_re.preimage_closure_eq_closure_preimage
        UpperHalfPlane.continuous_re,closure_Ioi]
      simp only [openingFoldLetter,openingFoldGenerator,openingFoldExterior,ite_eq_left hv,
        Bool.false_eq_true,ite_false,←QuotientGroup.mk_inv,mk_smul]
      have hh := opening_matrix_strict_left_side d ((openingMatrix d)⁻¹ • z)
      rw [smul_inv_smul] at hh
      exact hh.symm.trans not_le.symm
  · let w := ((D.chart v.val)⁻¹ • z)
    cases s
    · rw [closure_exterior_nonroot_mem_iff D d v hv]
      rw [mem_openingFoldExterior_nonroot D d v hv,
        opening_nonroot_letter_in_frame D d v hv]
      change 1 < (leafTranslation • w).re ↔ ¬w.re ≤ 0
      rw [old_fold_translation_real,not_le]
      constructor <;> intro h <;> linarith only [h]
    · rw [closure_exterior_nonroot_mem_iff D d v hv]
      rw [mem_openingFoldExterior_nonroot D d v hv,
        opening_nonroot_letter_in_frame D d v hv]
      change (leafTranslation⁻¹ • w).re < 0 ↔ ¬1 ≤ w.re
      have he := old_fold_translation_real (leafTranslation⁻¹ • w)
      rw [smul_inv_smul] at he
      rw [not_le]
      constructor <;> intro h <;> linarith only [h,he]

/-- The physical pairing in the other direction is the inverse
element of the same developed fold. -/
theorem opening_fold_letter_opposite_inverse {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (s : Bool) :
    openingFoldLetter D d (v,!s) = (openingFoldLetter D d (v,s))⁻¹ := by
  cases s <;> simp [openingFoldLetter]

/-- One open central region of the old root triangle is interior to
all paired sides after the degree-one opening. -/
def openingFoldBaseRegion : Set ℍ :=
  {z | (0 : ℝ)<z.re ∧ z.re<1 ∧ z.re<z.re^2+z.im^2}

theorem isOpen_openingFoldBaseRegion : IsOpen openingFoldBaseRegion := by
  unfold openingFoldBaseRegion
  exact (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
      (isOpen_lt UpperHalfPlane.continuous_re (by fun_prop)))

theorem opening_fold_base_disjoint_exterior {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (v : OpeningFoldIndex t) (s : Bool) :
    Disjoint openingFoldBaseRegion (openingFoldExterior D d v s) := by
  apply disjoint_left.mpr
  intro z hz he
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv] at he
    cases s
    · have h := left_exterior_real_neg hd (by simpa using he)
      exact not_lt_of_ge hz.1.le h
    · have h : 1 < z.re := by simpa using he
      exact not_lt_of_ge hz.2.1.le h
  · obtain ⟨p,hp,hEq⟩ := old_nonroot_address hv
    rw [openingFoldExterior,ite_eq_right hv,hEq] at he
    obtain ⟨w,hw,rfl⟩ := he
    have h := (actual_developed_nonroot_fold_between_target_sides D p hp (foldSide_ne_zero s) hw).1
    exact not_lt_of_ge hz.2.2.le h

end WP.V5.Brownian.BC.OpeningHead
