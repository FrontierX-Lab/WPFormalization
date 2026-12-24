import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjChart

/-! The literal product of two positive original sections compares
their actual affine maps into the projective spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u

private abbrev ground (W : X.Opens) : CommRingCat := Γ(X, W)
private abbrev res {U W : X.Opens} (h : W ≤ U) : ground U →+* ground W :=
  (X.presheaf.map (homOfLE h).op).hom

private def element {d : ℕ} (s : Grade d) : A :=
  actualZariskiLineSectionRing_gradeInclusion O u d s

private theorem element_mem {d : ℕ} (s : Grade d) : element O u (d := d) s ∈ G d := ⟨s, rfl⟩

private theorem element_mul {d e : ℕ} (s : Grade d) (t : Grade e) :
    element O u (d := d + e) (actualZariskiLinePowerSections_mul O u s t) =
      element O u (d := d) s * element O u (d := e) t :=
  (actualZariskiLineSectionRing_of_mul_of O u s t).symm

private abbrev U {d : ℕ} (s : Grade d) (i : ι) :=
  actualZariskiLinePowerSections_chartOpen O u (d := d) s i

/-- The actual product section is nonzero exactly on the intersection
of the original nonvanishing opens in each frame. -/
theorem actualZariskiLinePowerSections_chartOpen_mul {d e : ℕ} (s : Grade d) (t : Grade e) (i : ι) :
    U O u (d := d + e) (actualZariskiLinePowerSections_mul O u s t) i =
      U O u (d := d) s i ⊓ U O u (d := e) t i := by
  change X.basicOpen ((actualZariskiLinePowerSections_mul O u s t).val i) =
    X.basicOpen (s.val i) ⊓ X.basicOpen (t.val i)
  rw [show (actualZariskiLinePowerSections_mul O u s t).val i = s.val i * t.val i from rfl]
  exact X.basicOpen_mul _ _

private theorem chart_res_sum {d : ℕ} (s : Grade d) (i : ι) {W : X.Opens}
    (h : W ≤ U O u (d := d) s i) (a : A) :
    res h (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i a) =
      res (show W ≤ (⊤ : X.Opens) ⊓ O i from h.trans (X.basicOpen_le _))
        (actualZariskiLineSectionRing_chart O u i a) := by
  change (X.presheaf.map (homOfLE h).op) ((X.presheaf.map (homOfLE _).op) _) =
    (X.presheaf.map (homOfLE _).op) _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem eval_unit {d : ℕ} (s : Grade d) (i : ι) :
    IsUnit (actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
      (element O u (d := d) s)) := by
  change IsUnit (res (show U O u (d := d) s i ≤ (⊤ : X.Opens) ⊓ O i from X.basicOpen_le _)
    (actualZariskiLineSectionRing_chart O u i _))
  rw [show element O u (d := d) s = DirectSum.of (actualZariskiLinePowerSections O u) d s from rfl,
    actualZariskiLineSectionRing_chart_of]
  exact X.toRingedSpace.isUnit_res_basicOpen (s.val i)

section Product

variable {d e : ℕ}

private abbrev p (s : Grade d) (t : Grade e) : Grade (d + e) :=
  actualZariskiLinePowerSections_mul O u s t
private abbrev P (s : Grade d) (t : Grade e) (i : ι) :=
  U O u (d := d + e) (p O u s t) i
private theorem p_le_left (s : Grade d) (t : Grade e) (i : ι) : P O u s t i ≤ U O u s i :=
  (actualZariskiLinePowerSections_chartOpen_mul O u s t i).le.trans inf_le_left
private theorem p_le_right (s : Grade d) (t : Grade e) (i : ι) : P O u s t i ≤ U O u t i :=
  (actualZariskiLinePowerSections_chartOpen_mul O u s t i).le.trans inf_le_right

/-- The standard Proj restriction to the product denominator evaluates
to the literal restriction of the original left-denominator fractions. -/
theorem actualZariskiLineSectionProj_chartEval_mul (s : Grade d) (t : Grade e) (i : ι) :
    (actualZariskiLineSectionProj_chartEval O u (d := d + e) (p O u s t) i).comp
        (awayMap G (element_mem O u (d := e) t) (element_mul O u s t)) =
      (res (p_le_left O u s t i)).comp
        (actualZariskiLineSectionProj_chartEval O u (d := d) s i) := by
  let l := actualZariskiLineSectionRing_chartOpenEval O u (d := d) s i
  let r := actualZariskiLineSectionRing_chartOpenEval O u (d := e) t i
  let f := actualZariskiLineSectionRing_chartOpenEval O u (d := d + e) (p O u s t) i
  let z := element O u (d := d) s
  let w := element O u (d := e) t
  let q := element O u (d := d + e) (p O u s t)
  let aₗ := p_le_left O u s t i
  let aᵣ := p_le_right O u s t i
  have hId (a : A) : res (le_rfl : P O u s t i ≤ P O u s t i) (f a) = f a := by
    change (X.presheaf.map (𝟙 (op (P O u s t i)))) (f a) = f a
    exact ConcreteCategory.congr_hom (X.presheaf.map_id _) (f a)
  have hL (a : A) : res aₗ (l a) = f a := by
    rw [chart_res_sum, ← chart_res_sum O u (d := d + e) (p O u s t) i le_rfl a]
    exact hId a
  have hR (a : A) : res aᵣ (r a) = f a := by
    rw [chart_res_sum, ← chart_res_sum O u (d := d + e) (p O u s t) i le_rfl a]
    exact hId a
  obtain ⟨vₗ,hvₗ⟩ := isUnit_iff_exists_inv.mp (eval_unit O u (d := d) s i)
  obtain ⟨vᵣ,hvᵣ⟩ := isUnit_iff_exists_inv.mp (eval_unit O u (d := e) t i)
  let v := res aₗ vₗ * res aᵣ vᵣ
  have hₗ : f z * res aₗ vₗ = 1 := by rw [← hL, ← map_mul, hvₗ, map_one]
  have hᵣ : f w * res aᵣ vᵣ = 1 := by rw [← hR, ← map_mul, hvᵣ, map_one]
  have hv : f q * v = 1 := by
    change f (element O u (d := d + e) (p O u s t)) * _ = _
    rw [element_mul, map_mul]
    calc
      f z * f w * (res aₗ vₗ * res aᵣ vᵣ) =
          (f z * res aₗ vₗ) * (f w * res aᵣ vᵣ) := by ac_rfl
      _ = 1 := by rw [hₗ, hᵣ, one_mul]
  have hCancel : f w * v = res aₗ vₗ := by
    change f w * (res aₗ vₗ * res aᵣ vᵣ) = _
    rw [mul_left_comm, hᵣ, mul_one]
  apply RingHom.ext
  intro b
  obtain ⟨k,a,ha,rfl⟩ := Away.mk_surjective G (element_mem O u (d := d) s) b
  have hmk : actualZariskiLineSectionProj_chartEval O u (d := d) s i
        (Away.mk G (element_mem O u (d := d) s) k a ha) = l a * vₗ ^ k :=
    actualZariskiLineSectionProj_chartEval_mk O u (d := d) s i k a ha vₗ hvₗ
  simp only [RingHom.comp_apply, awayMap_mk,
    actualZariskiLineSectionProj_chartEval_mk O u (d := d + e) (p O u s t) i k _ _ v hv,
    map_mul, map_pow]
  calc
    f a * f w ^ k * v ^ k = res aₗ (l a * vₗ ^ k) := by
      rw [map_mul, map_pow, hL, mul_assoc, ← mul_pow, hCancel]
    _ = _ := (congrArg (res aₗ) hmk).symm

/-- The original projective chart for a product section is the
restriction of the projective chart of its left factor. -/
theorem actualZariskiLineSectionProj_chartMap_mul_left (s : Grade d) (t : Grade e) (i : ι)
    (hd : 0 < d) :
    X.homOfLE (p_le_left O u s t i) ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s i hd =
      actualZariskiLineSectionProj_chartMap O u (d := d + e) (p O u s t) i
        (hd.trans_le (Nat.le_add_right d e)) := by
  let Uₚ := P O u s t i
  let h := p_le_left O u s t i
  let M := awayMap G (element_mem O u (d := e) t) (element_mul O u s t)
  let f := actualZariskiLineSectionProj_chartEval O u (d := d + e) (p O u s t) i
  let j := Proj.awayι G (element O u (d := d) s) (element_mem O u (d := d) s) hd
  let jₚ := Proj.awayι G (element O u (d := d + e) (p O u s t))
    (element_mem O u (d := d + e) (p O u s t)) (hd.trans_le (Nat.le_add_right d e))
  have he : CommRingCat.ofHom (actualZariskiLineSectionProj_chartEval O u (d := d) s i) ≫
      X.presheaf.map (homOfLE h).op = CommRingCat.ofHom M ≫ CommRingCat.ofHom f :=
    congrArg CommRingCat.ofHom (actualZariskiLineSectionProj_chartEval_mul O u s t i).symm
  have hj : Spec.map (CommRingCat.ofHom M) ≫ j = jₚ :=
    Proj.SpecMap_awayMap_awayι G (element_mem O u (d := d) s) hd
      (element_mem O u (d := e) t) (element_mul O u s t)
  change X.homOfLE h ≫ (U O u (d := d) s i).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (actualZariskiLineSectionProj_chartEval O u (d := d) s i)) ≫ j =
    Uₚ.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) ≫ jₚ
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc Uₚ _ h,
    ← Spec.map_comp_assoc, he, Spec.map_comp_assoc, hj]

private theorem cast_section_coefficient {m n : ℕ} (h : m = n) (a : Grade m) (i : ι) :
    (h ▸ a : Grade n).val i = a.val i := by
  cases h
  rfl

private theorem chartMap_cast {m n : ℕ} (h : m = n) (a : Grade m) (b : Grade n)
    (hab : (h ▸ a : Grade n) = b) (i : ι) (hm : 0 < m) (hn : 0 < n)
    (hle : U O u (d := m) a i ≤ U O u (d := n) b i) :
    X.homOfLE hle ≫ actualZariskiLineSectionProj_chartMap O u (d := n) b i hn =
      actualZariskiLineSectionProj_chartMap O u (d := m) a i hm := by
  cases h
  cases hab
  have hId : X.homOfLE (le_rfl : U O u (d := m) a i ≤ U O u (d := m) a i) = 𝟙 _ := by
    apply (cancel_mono (U O u (d := m) a i).ι).mp
    rw [Scheme.homOfLE_ι, Category.id_comp]
  exact (actualZariskiLineSectionProj_chartMap_overlap O u (d := m) a i i hm hle le_rfl).trans (by
    rw [hId, Category.id_comp])

/-- The original projective chart for a product section is also
the restriction of the projective chart of its right factor. -/
theorem actualZariskiLineSectionProj_chartMap_mul_right (s : Grade d) (t : Grade e) (i : ι)
    (he : 0 < e) :
    X.homOfLE (p_le_right O u s t i) ≫ actualZariskiLineSectionProj_chartMap O u (d := e) t i he =
      actualZariskiLineSectionProj_chartMap O u (d := d + e) (p O u s t) i
        (he.trans_le (Nat.le_add_left e d)) := by
  let h := Nat.add_comm d e
  have hSec : (h ▸ p O u s t : Grade (e + d)) = p O u t s := by
    apply Subtype.ext
    funext j
    rw [cast_section_coefficient]
    change s.val j * t.val j = t.val j * s.val j
    exact mul_comm _ _
  have hOpen : P O u s t i ≤ P O u t s i := le_of_eq
    ((actualZariskiLinePowerSections_chartOpen_mul O u s t i).trans
      ((inf_comm _ _).trans (actualZariskiLinePowerSections_chartOpen_mul O u t s i).symm))
  have hComp : X.homOfLE hOpen ≫ X.homOfLE (p_le_left O u t s i) =
      X.homOfLE (p_le_right O u s t i) := by
    apply (cancel_mono (U O u (d := e) t i).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  calc
    _ = X.homOfLE hOpen ≫ actualZariskiLineSectionProj_chartMap O u
        (d := e + d) (p O u t s) i (he.trans_le (Nat.le_add_right e d)) := by
      rw [← actualZariskiLineSectionProj_chartMap_mul_left, ← Category.assoc, hComp]
    _ = _ := chartMap_cast O u h (p O u s t) (p O u t s) hSec i _ _ hOpen


/-- The original Proj maps defined by different positive denominator
sections and different true local frames agree on their overlap. -/
theorem actualZariskiLineSectionProj_chartMap_pair (s : Grade d) (t : Grade e)
    (i j : ι) (hd : 0 < d) (he : 0 < e) (hu : IsUnit (u i j))
    {W : X.Opens} (hs : W ≤ U O u (d := d) s i) (ht : W ≤ U O u (d := e) t j) :
    X.homOfLE hs ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s i hd =
      X.homOfLE ht ≫ actualZariskiLineSectionProj_chartMap O u (d := e) t j he := by
  let V : X.Opens := ⊤ ⊓ (O i ⊓ O j)
  have hsi : U O u (d := d) s i ≤ (⊤ : X.Opens) ⊓ O i := X.basicOpen_le _
  have htj : U O u (d := e) t j ≤ (⊤ : X.Opens) ⊓ O j := X.basicOpen_le _
  have hW : W ≤ V := le_inf le_top
    (le_inf (hs.trans (hsi.trans inf_le_right)) (ht.trans (htj.trans inf_le_right)))
  have hti : W ≤ U O u (d := e) t i := by
    apply le_trans _ (inf_le_right : V ⊓ U O u (d := e) t i ≤ _)
    rw [show V ⊓ U O u (d := e) t i = V ⊓ U O u (d := e) t j from
      actualZariskiLinePowerSections_chartOpen_overlap O u (d := e) t i j hu]
    exact le_inf hW ht
  have hP : W ≤ P O u s t i := le_trans (le_inf hs hti)
    (actualZariskiLinePowerSections_chartOpen_mul O u s t i).symm.le
  have hLs : X.homOfLE hP ≫ X.homOfLE (p_le_left O u s t i) = X.homOfLE hs := by
    apply (cancel_mono (U O u (d := d) s i).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hRt : X.homOfLE hP ≫ X.homOfLE (p_le_right O u s t i) = X.homOfLE hti := by
    apply (cancel_mono (U O u (d := e) t i).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hProd :
      X.homOfLE hs ≫ actualZariskiLineSectionProj_chartMap O u (d := d) s i hd =
        X.homOfLE hti ≫ actualZariskiLineSectionProj_chartMap O u (d := e) t i he := by
    rw [← hLs, ← hRt, Category.assoc, Category.assoc,
      actualZariskiLineSectionProj_chartMap_mul_left,
      actualZariskiLineSectionProj_chartMap_mul_right]
  exact hProd.trans
    (actualZariskiLineSectionProj_chartMap_overlap O u (d := e) t i j he hti ht)

end Product

end WP.AlgebraicGeometry
