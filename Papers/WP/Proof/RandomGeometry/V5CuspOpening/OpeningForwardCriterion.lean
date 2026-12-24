import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeOriginalTerminalRelation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonMarkedFamily
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPSLDecoder
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldRepresentation
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningCanonicalMarking
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineCuffTransitivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningPositiveMarkedDensity

/-! The ordered origin word pins the root gauge of a marked positive opening.
Conjugacy in one shape descends to an old two-cusp conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead FiniteForestCoding SideDevelopment OriginLevelDictionary

private theorem opening_projective_conjugation (A B C : SL(2, ℝ))
    (hB : 0 < Matrix.trace B.val) (hC : 0 < Matrix.trace C.val)
    (h : project A * project B * (project A)⁻¹ = project C) : A * B = C * A := by
  rw [← map_inv,← map_mul,← map_mul] at h
  rcases sl2_eq_or_eq_neg_of_projective_eq _ _ h with e | e
  · rw [e]
    group
  · rw [e,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,trace_conjugate] at hC
    linarith

private theorem opening_root_gauge {t u d : ℝ} (hd : 0 < d) (ht : 0 < t)
    (a : PSL2) (hA : a * project (openingMatrix d) * a⁻¹ = project (openingMatrix d))
    (hU : a * project (actualFiniteWPLowerUnipotent t) * a⁻¹ =
      project (actualFiniteWPLowerUnipotent u)) :
    a * project leafTranslationSL * a⁻¹ = project leafTranslationSL := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  have hd' : 0 < Matrix.trace (openingMatrix d).val := by
    change 0 < Matrix.trace !![1+d,1;d,1]
    rw [Matrix.trace_fin_two]
    simp
    linarith
  have hL (r : ℝ) : 0 < Matrix.trace (actualFiniteWPLowerUnipotent r).val := by
    norm_num [actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have hK := opening_projective_conjugation A _ _ hd' hd' hA
  have hQ := opening_projective_conjugation A _ _ (hL t) (hL u) hU
  have hab : A 0 1 = 0 := by
    have h0 := congrArg (fun M : SL(2, ℝ) => M 0 0) hQ
    by_contra hn
    simp [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two,hn,ht.ne'] at h0
  have hac : A 1 0 = 0 := by
    have h1 := congrArg (fun M : SL(2, ℝ) => M 0 0) hK
    simp [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hab] at h1
    linarith
  have h2 : A 0 0 = A 1 1 := by
    have h := congrArg (fun M : SL(2, ℝ) => M 0 1) hK
    simpa [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hab] using h
  have hSame : A * leafTranslationSL = leafTranslationSL * A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [leafTranslationSL,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
        Fin.sum_univ_two,hab,hac,h2]
  change project A * _ * (project A)⁻¹ = _
  rw [← map_mul,hSame,map_mul,mul_inv_cancel_right]

private def openingMarkedWord {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) : FreeGroup (LeafIndex s) →* PSL2 :=
  (openingFoldHom R.geometry.atlas d).comp
    (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)).toMonoidHom

private theorem opening_marked_root {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) :
    openingMarkedWord x R d (FreeGroup.of (.inl ())) = project (openingMatrix d) := by
  simp only [openingMarkedWord,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,openingFoldHom,FreeGroup.lift_apply_of]
  have h : (actualLeafIndexEquiv ⟨s, x⟩ (.inl ())).val = rootVertex _ := rfl
  rw [openingFoldGenerator,ite_eq_left h]
  rfl

private theorem opening_marked_other {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) (i : LeafNodeIndex s) :
    openingMarkedWord x R d (FreeGroup.of (.inr i)) =
      openingMarkedWord x R 0 (FreeGroup.of (.inr i)) := by
  simp only [openingMarkedWord,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,openingFoldHom,FreeGroup.lift_apply_of]
  have h : (actualLeafIndexEquiv ⟨s, x⟩ (.inr i)).val ≠ rootVertex _ := by
    intro he
    have H := (actualLeafIndexEquiv ⟨s, x⟩).injective
      (show actualLeafIndexEquiv ⟨s, x⟩ (.inr i) = actualLeafIndexEquiv ⟨s, x⟩ (.inl ())
        from Subtype.ext he)
    cases H
  rw [openingFoldGenerator,openingFoldGenerator,ite_eq_right h,ite_eq_right h]

private theorem opening_marked_period {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ openingMarkedWord x R d
      (actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())) =
      project (actualFiniteWPLowerUnipotent t) := by
  let D := R.geometry.atlas
  let Q := finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩
  let S := finiteOriginScale (⟨s, x⟩ : FiniteTree)
  let t := S * Q 1 0 ^ 2
  let W := actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())
  let F := finiteRawOriginCornerFrame D (rootVertex (.inl ⟨s, x⟩)) 0
  have hQ : Q 0 0 = 0 := by
    unfold Q finiteOriginRawRootFrameSL
    simp [Matrix.SpecialLinearGroup.coe_mul,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,
      WP.Geometry.HyperbolicCollar.diagonal_val]
  have hS : 0 < S := actual_finiteOriginScale_positive ⟨⟨s, x⟩, hx⟩
  have ht : 0 ≤ t := mul_nonneg hS.le (sq_nonneg _)
  have he : openingMarkedWord x R 0 W = project (actualFiniteWPLowerUnipotent t) := by
    obtain ⟨w,_,hG,hW⟩ := actual_finite_origin_exact_ordered_period ⟨⟨s, x⟩, hx⟩ D
    have hu : FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) W = w := by
      have hi : Function.Injective (fun b : OpeningFoldIndex ⟨s, x⟩ => b.val.val) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      apply FreeGroup.map_injective hi
      unfold W
      rw [map_mul,map_mul,hW,actual_finite_shape_terminal_word_address]
      rw [FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,FreeGroup.map.of]
      rfl
    have hF : project Q = F := finite_origin_raw_root_frame_projects ⟨⟨s, x⟩, hx⟩ D
    have hC : openingFoldHom D 0 w = F*originHorizontalTranslation (-S)*F⁻¹ := by
      change F⁻¹ * openingFoldHom D 0 w * F = originHorizontalTranslation (-S) at hG
      rw [← hG]
      group
    change openingFoldHom D 0 (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) W) = _
    rw [hu,hC,← hF]
    change project Q * project (unipotent (-S)) * (project Q)⁻¹ = _
    simpa only [map_mul,map_inv,neg_neg,t] using
      congrArg project (actual_finite_wp_lower_unipotent_conjugation Q (-S) hQ)
  have hT : openingMarkedWord x R d (actualFiniteShapeTerminalWord s) =
      openingMarkedWord x R 0 (actualFiniteShapeTerminalWord s) := by
    rw [actualFiniteShapeTerminalWord,map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun i _ => opening_marked_other x R d i))
  have hD : openingMatrix d = openingMatrix 0 * actualFiniteWPLowerUnipotent d := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [openingMatrix,actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply,Fin.sum_univ_two]
  have ht' : actualFiniteWPLowerUnipotent (t+d) =
      actualFiniteWPLowerUnipotent t * actualFiniteWPLowerUnipotent d := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨t+d,add_pos_of_nonneg_of_pos ht hd,?_⟩
  rw [map_mul,hT,opening_marked_root,hD,map_mul,← mul_assoc,ht',map_mul,← he]
  unfold W
  rw [map_mul,opening_marked_root]

private theorem opening_old_word_conjugacy {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩)
    {d : ℝ} (hd : 0 < d) (a : PSL2)
    (he : ∀ w, a * openingMarkedWord x R d w * a⁻¹ = openingMarkedWord y S d w) :
    ∀ w, a * openingMarkedWord x R 0 w * a⁻¹ = openingMarkedWord y S 0 w := by
  obtain ⟨t,ht,ht'⟩ := opening_marked_period x hx R d hd
  obtain ⟨u,_,hu'⟩ := opening_marked_period y hy S d hd
  have hA := he (FreeGroup.of (.inl ()))
  rw [opening_marked_root,opening_marked_root] at hA
  have hU : a * project (actualFiniteWPLowerUnipotent t) * a⁻¹ =
      project (actualFiniteWPLowerUnipotent u) := by
    rw [← ht',← hu',he]
  have h0 := opening_root_gauge hd ht a hA hU
  have hM : (MulAut.conj a).toMonoidHom.comp (openingMarkedWord x R 0) =
      openingMarkedWord y S 0 := by
    apply FreeGroup.ext_hom
    rintro (⟨⟩|i)
    · change a * openingMarkedWord x R 0 _ * a⁻¹ = _
      rw [opening_marked_root,opening_marked_root]
      simpa only [show openingMatrix 0 = leafTranslationSL from by
        apply Subtype.ext
        simp [openingMatrix,leafTranslationSL]] using h0
    · change a * openingMarkedWord x R 0 (FreeGroup.of (.inr i)) * a⁻¹ = _
      rw [← opening_marked_other x R d i,← opening_marked_other y S d i,he]
  exact fun w => DFunLike.congr_fun hM w

set_option maxHeartbeats 1400000 in
-- Fixed shape deck maps are implemented through both original free-word carriers.
private theorem opening_marked_shape_rigidity {s : Shape} {x y : Coordinates s}
    (hN : 2 ≤ s.numLeaves)
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    {d : ℝ} (hd : 0 < d) (a : PSL2)
    (he : ∀ w, a * openingMarkedWord x R.val d w * a⁻¹ = openingMarkedWord y S.val d w) :
    x = y := by
  let K := actualFiniteCommonShapeDeckChange x y R.val S.val
  let Γ := actualGroup R.val.geometry.atlas R.val.geometry.holonomy
  let Λ := actualGroup S.val.geometry.atlas S.val.geometry.holonomy
  have hM := opening_old_word_conjugacy hx hy R.val S.val hd a he
  have hE (b : Deck Γ) : a * (b : PSL2) * a⁻¹ = (K b : PSL2) := by
    obtain ⟨w,rfl⟩ := (actualFiniteShapeWordEquiv x R.val).surjective b
    dsimp only [K,actualFiniteCommonShapeDeckChange,MulEquiv.trans_apply]
    rw [MulEquiv.symm_apply_apply]
    exact hM w
  have hG : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      change a * b * a⁻¹ ∈ Λ.val.group
      exact (hE ⟨b,hb⟩).symm ▸ (K ⟨b,hb⟩).property
    · intro hz
      obtain ⟨b,hb⟩ := K.surjective (⟨z,hz⟩ : Deck Λ)
      exact ⟨b,b.property,(hE b).trans (congrArg Subtype.val hb)⟩
  have hP (j : Fin (s.numLeaves + 2)) : ∃ b : Deck Λ,
      a * (R.val.cusps.peripheral.generator j : PSL2) * a⁻¹ =
        (b : PSL2) * (S.val.cusps.peripheral.generator j : PSL2) * (b : PSL2)⁻¹ := by
    refine ⟨1,?_⟩
    rw [Subgroup.coe_one,one_mul,inv_one,mul_one,hE]
    exact congrArg Subtype.val (actual_finite_common_shape_deck_change_peripherals hx hy R S j)
  have h := actual_finite_tree_injective_of_psl_cusp_conjugacy
    ⟨⟨s, x⟩, hx⟩ ⟨⟨s, y⟩, hy⟩ R.val S.val hN hN a hG (hP _) (hP _)
  exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2

private theorem opening_word_evaluation {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) (hd : 0 ≤ d) (w : FreeGroup (LeafIndex s)) :
    (openingFoldRepresentation R d hd).hom (actualFiniteShapeWordEquiv x R w) =
      openingMarkedWord x R d w :=
  opening_marking_on_word R.geometry.atlas R.geometry.holonomy d hd
    (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) w) _ rfl

/-- The genuine marked opening is unchanged on the entire non-root free
subgroup, including arbitrary words with inverses. -/
theorem opening_nonroot_word_fixed {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) (hd : 0 ≤ d)
    (w : FreeGroup (LeafNodeIndex s)) :
    let b := actualFiniteShapeWordEquiv x R (FreeGroup.map Sum.inr w)
    (openingFoldRepresentation R d hd).hom b = (b : PSL2) := by
  intro b
  let J := FreeGroup.map (Sum.inr : LeafNodeIndex s → LeafIndex s)
  have he : (openingMarkedWord x R d).comp J = (openingMarkedWord x R 0).comp J := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,J,FreeGroup.map.of]
    exact opening_marked_other x R d i
  unfold b
  rw [opening_word_evaluation]
  exact DFunLike.congr_fun he w

/-- In particular, the ordered product opposite the opened root and
the distinguished origin has literally the same holonomy. -/
theorem opening_ordered_terminal_fixed {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (d : ℝ) (hd : 0 ≤ d) :
    let b := actualFiniteShapeWordEquiv x R (actualFiniteShapeTerminalWord s)
    (openingFoldRepresentation R d hd).hom b = (b : PSL2) := by
  intro b
  unfold b
  rw [opening_word_evaluation]
  change openingMarkedWord x R d (actualFiniteShapeTerminalWord s) =
    openingMarkedWord x R 0 (actualFiniteShapeTerminalWord s)
  rw [actualFiniteShapeTerminalWord,map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun i _ => opening_marked_other x R d i))

set_option maxHeartbeats 1500000 in
-- All positive representatives share one marking and one shape word alphabet.
/-- A fixed-shape marked lift of the genuine positive opening is
injective, independently of any FN coordinate or measure formula. -/
theorem opening_marked_family_injective {s : Shape} (hN : 2 ≤ s.numLeaves)
    (x : Coordinates s) (R : FiniteRealization ⟨s, x⟩)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {Z : CofiniteSurfaceGroup} {P : PeripheralSystem Z.val (s.numLeaves + 2)}
    {L : Fin (s.numLeaves + 2) → ℝ}
    (E : Deck Z.val ≃* Deck (openingOldReference R).val)
    (f : {y : Coordinates s // StrictAdmissible 0 s y} → BorderedWP.MarkedRepresentation P L)
    {d : ℝ} (hd : 0 < d)
    (hf : ∀ y a, (f y).val.hom a =
      (openingFoldRepresentation (S y).val d hd.le).hom
        (actualFiniteCommonShapeDeckChange x y.val R (S y).val (E a))) :
    Function.Injective (fun y => BorderedWP.toMarkedClass (f y)) := by
  intro y z h
  obtain ⟨a,ha⟩ := WP.V5.BoundaryRelabelProposal.actual_mixed_marked_conjugate_of_class_eq
    (f y) (f z) h
  apply Subtype.ext
  apply @opening_marked_shape_rigidity s y.val z.val hN y.property z.property
    (inst y.val) (inst z.val) (S y) (S z) d hd a⁻¹
  intro w
  have he := ha (E.symm (actualFiniteShapeWordEquiv x R w))
  simp only [hf,E.apply_symm_apply,actualFiniteCommonShapeDeckChange,MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply] at he
  rw [inv_inv,← opening_word_evaluation y.val (S y).val d hd.le w,
    ← opening_word_evaluation z.val (S z).val d hd.le w]
  exact he.symm

end WP.V5.Brownian.BC.FiniteForestGeometry

end

/-! On an injective shape, the forward signed Fenchel--Nielsen twist
identities force an invertible differential and a single inverse chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- Twist columns and the signed pairing imply full rank, without a
separate nonsingularity hypothesis on the cuff differential. -/
theorem opening_cuff_bijective {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hN : Fintype.card ι = Fintype.card κ)
    (G : ((Fin 2 × κ) → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ))
    (V : ι → (Fin 2 × κ) → ℝ) (ε : ι → ℝ)
    (hV : ∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0, Pi.single i 1))
    (hP : ∀ i v, (actualOriginLogLambdaMatrix κ).toBilin' (V i) v = -ε i * (G v).1 i) :
    Function.Bijective G := by
  let T (c : ι → ℝ) := ∑ i, c i • V i
  have hT (c : ι → ℝ) : G (T c) = (0,c) := by
    unfold T
    rw [map_sum]
    simp only [map_smul,fun i => (hV i).2]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      exact (pi_eq_sum_univ' c).symm
  let B := (actualOriginLogLambdaMatrix κ).toBilin'
  have hB : B.Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    intro he
    have h := actual_origin_log_lambda_matrix_volume κ
    rw [he,Real.sqrt_zero] at h
    exact (by positivity : 0 < (2 : ℝ)^Fintype.card κ).ne h
  let A := (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp G.toLinearMap
  have hA : Function.Surjective A := by
    by_contra hn
    rw [← LinearMap.range_eq_top,← Ne,← lt_top_iff_ne_top] at hn
    obtain ⟨φ,hφ,hK⟩ := (LinearMap.range A).exists_le_ker_of_lt_top hn
    let c (i : ι) := -ε i * φ (Pi.single i 1)
    have h0 : T c = 0 := by
      apply hB.1
      intro v
      have hf : φ (A v) = 0 := hK ⟨v,rfl⟩
      rw [pi_eq_sum_univ' (A v),map_sum] at hf
      rw [← hf]
      unfold T
      rw [map_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [B,c,map_smul,LinearMap.smul_apply,hP,smul_eq_mul]
      change -ε i * _ * (-ε i * (G v).1 i) = (G v).1 i * _
      rcases (hV i).1 with h | h <;> rw [h] <;> ring
    have hc : c = 0 := by
      have h := hT c
      rw [h0,map_zero] at h
      exact (congrArg Prod.snd h).symm
    apply hφ
    apply LinearMap.ext
    intro x
    rw [pi_eq_sum_univ' x,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h : φ (Pi.single i 1) = 0 := by
      have hi := congrFun hc i
      rcases (hV i).1 with he | he <;> simpa [c,he] using hi
    rw [map_smul,h,smul_zero]
  have hSur : Function.Surjective G := by
    rintro ⟨u,v⟩
    obtain ⟨x,hx⟩ := hA u
    change (G x).1 = u at hx
    refine ⟨x + T (v - (G x).2),?_⟩
    rw [map_add,hT]
    exact Prod.ext (by simp [hx]) (by simp)
  have he : Module.finrank ℝ ((Fin 2 × κ) → ℝ) = Module.finrank ℝ ((ι → ℝ) × (ι → ℝ)) := by
    simp [Module.finrank_prod,hN,two_mul]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := G.toLinearMap) he).mpr hSur,hSur⟩

/-- An injective strict differential chart on an open set has a canonical
single continuous inverse, agreeing with the differential local inverses. -/
theorem opening_partial_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (s : Set E) (hs : IsOpen s) (hi : InjOn f s)
    (hf : ∀ x ∈ s, ∃ A : E ≃L[ℝ] F, HasStrictFDerivAt f (A : E →L[ℝ] F) x) :
    ∃ H : OpenPartialHomeomorph E F, H.source = s ∧ (H : E → F) = f := by
  let e := hi.toPartialEquiv f s
  have he (x : E) (hx : x ∈ s) : ∀ᶠ z in 𝓝 x, e.symm (f z) = z := by
    filter_upwards [hs.mem_nhds hx] with z hz using e.left_inv hz
  have hc : ContinuousOn f s := by
    intro x hx
    obtain ⟨A,hA⟩ := hf x hx
    exact hA.continuousAt.continuousWithinAt
  have hc' : ContinuousOn e.symm (f '' s) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hA⟩ := hf x hx
    exact (hA.to_local_left_inverse (he x hx)).continuousAt.continuousWithinAt
  have ho : IsOpen (f '' s) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hA⟩ := hf x hx
    rw [← hA.map_nhds_eq_of_equiv]
    exact image_mem_map (hs.mem_nhds hx)
  exact ⟨⟨⟨e,hc,hc'⟩,hs,ho⟩,rfl,rfl⟩

end WP.V5.Brownian.BC.FiniteForestGeometry

end

/-! A direct forward differential criterion for arbitrary positive
boundary length. The marked chart is injective by its actual holonomy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.OpeningHead

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)
local notation "I(" n ")" => Fin (pantsDimension 0 (n + 2))

section Forward

variable {N : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (N + 2)} {D : ReferencePants R P 0}
  {l : Fin (N + 2) → ℝ}
  (F : BorderedWP.ClassicalFNCoordinates D l)
  (i : ActualFiniteWPLabelledShape N)
  (chart : ActualFiniteWPStrictShapeCell i → BorderedWP.MarkedClass P l)

/-- Genuine FN lengths and twists expressed in the old strict log-ratio variables.
The arbitrary off-domain value is never used in a derivative. -/
def openingPhysicalFN : Flat(i.1.val) → FNCoordinateSpace 0 (N + 2) :=
  Function.extend (openingAngleLog i) (fun y => (F.chart (chart y)).val) 0

theorem opening_physical_fn_apply (y : ActualFiniteWPStrictShapeCell i) :
    openingPhysicalFN F i chart (openingAngleLog i y) = (F.chart (chart y)).val := by
  have hi : Function.Injective (openingAngleLog i) := by
    intro x z h
    have hr := (actualFiniteWPLogPairFlat i.1.val).injective h
    apply Subtype.ext
    funext j
    exact actual_bc_angle_log_ratios_injOn
      (actual_bc_strict_node_angles _ 0 _ x.property j)
      (actual_bc_strict_node_angles _ 0 _ z.property j) (congrFun hr j)
  exact hi.extend_apply _ _ y

/-- Only the forward Jacobian and its physical twist contractions.
No inverse, nonsingularity, chart or volume assumptions occur here. -/
def OpeningForwardTwists : Prop :=
  ∀ y : ActualFiniteWPStrictShapeCell i,
    ∃ (G : Flat(i.1.val) →L[ℝ] FNCoordinateSpace 0 (N + 2))
      (V : I(N) → Flat(i.1.val)) (ε : I(N) → ℝ),
      HasStrictFDerivAt (openingPhysicalFN F i chart) G (openingAngleLog i y) ∧
      (∀ j, (ε j = 1 ∨ ε j = -1) ∧ G (V j) = (0, Pi.single j 1)) ∧
      ∀ j v, (actualOriginLogLambdaMatrix (Fin i.1.val.numNodes)).toBilin' (V j) v =
        -ε j * (G v).1 j

set_option maxHeartbeats 1300000 in
-- The coordinate space and its continuous linear inverse have different dependent indices.
/-- Derive the entire inverse chart and differential on the actual open image. -/
theorem opening_cuff_readout_of_forward (hi : Function.Injective chart)
    (h : OpeningForwardTwists F i chart) : OpeningCuffReadout F i chart := by
  let f := openingPhysicalFN F i chart
  let s := i.1.val
  let O := range (openingAngleLog i)
  have ho : IsOpen O := (opening_angle_log_volume i).2.1
  have hinj : InjOn f O := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    unfold f at he
    rw [opening_physical_fn_apply,opening_physical_fn_apply] at he
    exact congrArg (openingAngleLog i) (hi (F.chart.injective (Subtype.ext he)))
  have hN : Fintype.card I(N) = Fintype.card (Fin s.numNodes) := by
    have hSize (t : Shape) : t.numLeaves = t.numNodes + 1 := by
      induction t with
      | nil => rfl
      | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega
    have he : N = s.numNodes + 1 := i.1.property.symm.trans (hSize s)
    simp only [Fintype.card_fin,pantsDimension]
    omega
  have hd (x) (hx : x ∈ O) : ∃ (G : Flat(s) ≃L[ℝ] FNCoordinateSpace 0 (N + 2))
      (V : I(N) → Flat(s)) (ε : I(N) → ℝ),
      HasStrictFDerivAt f (G : Flat(s) →L[ℝ] FNCoordinateSpace 0 (N + 2)) x ∧
      (∀ j, (ε j = 1 ∨ ε j = -1) ∧ G (V j) = (0, Pi.single j 1)) ∧
      ∀ j v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V j) v =
        -ε j * (G v).1 j := by
    obtain ⟨y,rfl⟩ := hx
    obtain ⟨G,V,ε,hG,hV,hP⟩ := h y
    have hb := opening_cuff_bijective hN G V ε hV hP
    exact ⟨(LinearEquiv.ofBijective G.toLinearMap hb).toContinuousLinearEquiv,V,ε,hG,hV,hP⟩
  obtain ⟨H,hS,hH⟩ := opening_partial_inverse f O ho hinj (by
    intro x hx
    obtain ⟨G,_,_,hG,_⟩ := hd x hx
    exact ⟨G,hG⟩)
  refine ⟨H,fun y => ⟨hS.symm ▸ (show openingAngleLog i y ∈ O from ⟨y,rfl⟩),?_⟩,?_⟩
  · rw [hH]
    exact (opening_physical_fn_apply F i chart y).symm
  · intro x hx
    obtain ⟨G,V,ε,hG,hV,hP⟩ := hd x hx
    refine ⟨G,V,ε,?_,hV,hP⟩
    rw [hH]
    apply hG.to_local_left_inverse
    filter_upwards [ho.mem_nhds hx] with z hz
    rw [← hH]
    exact H.left_inv (hS.symm ▸ hz)

end Forward

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

set_option maxHeartbeats 1400000 in
-- The source and target representations have two different reference groups.
/-- The genuine opened lifts are continuous and injective on each strict shape. -/
theorem exists_injective_opened_marked_cell (hN : 2 ≤ N)
    (i : ActualFiniteWPLabelledShape N) :
    ∃ f : ActualFiniteWPStrictShapeCell i →
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      Continuous f ∧ Function.Injective f ∧ ∀ y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (f y))) := by
  classical
  by_cases hx : Nonempty (ActualFiniteWPStrictShapeCell i)
  · rcases i with ⟨⟨s,rfl⟩,p⟩
    obtain ⟨x⟩ := hx
    let R := actualFiniteWPNormalizedRealization ⟨⟨s,x.val⟩,x.property⟩
    let S (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
      actualFiniteWPNormalizedRealization ⟨⟨s,y.val⟩,y.property⟩
    obtain ⟨E,f,hf,hLabels,hF⟩ := exists_positive_marked_shape_family x.val x.property
      (fun _ => inferInstance) R S W p hL
    have hπ : Continuous (fun η : BorderedWP.MarkedRepresentation W.referencePeripheral
        (oneBoundaryLengths (s.numLeaves + 2) L) => BorderedWP.toMarkedClass η) :=
      continuous_quot_mk
    refine ⟨fun y => BorderedWP.toMarkedClass (f y),hπ.comp hf,
      opening_marked_family_injective hN x.val R.val (fun _ => inferInstance) S E f
        (openingStrength_pos hL) (fun y => (hF y).1),fun y => ⟨f y,rfl,(hF y).2,fun j => ?_⟩⟩
    let K := actualFiniteCommonShapeDeckChange x.val y.val R.val (S y).val
    have hP := actual_finite_common_shape_deck_change_peripherals x.property y.property R (S y)
      (labelMap s.numLeaves p j)
    obtain ⟨c,hc'⟩ := isConj_iff.mp (hLabels j).symm
    have he := congrArg K hc'
    rw [map_mul,map_mul,map_inv] at he
    refine ⟨K c,?_⟩
    rw [(hF y).1]
    apply congrArg (openingFoldRepresentation (S y).val (openingStrength L)
      (openingStrength_pos hL).le).hom
    change K _ = K c * (S y).val.cusps.peripheral.generator (labelMap s.numLeaves p j) * _
    rw [← he]
    exact congrArg (fun b => K c * b * (K c)⁻¹) hP
  · let f (y : ActualFiniteWPStrictShapeCell i) :
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L) := (hx ⟨y⟩).elim
    refine ⟨f,?_,fun y _ _ => (hx ⟨y⟩).elim,fun y => (hx ⟨y⟩).elim⟩
    exact continuous_iff_continuousAt.mpr (fun y => (hx ⟨y⟩).elim)

/-- Two geometric checks on actual marked shapes suffice. The angular
parameterization, local invertibility, WP density and measure descent
are conclusions, with no corresponding assumptions. -/
theorem opening_mixture_from_forward_twists (hN : 2 ≤ N) :
    ∃ chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      (∀ i, Continuous (chart i)) ∧ (∀ i, Function.Injective (chart i)) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (chart i y)))) ∧
      ((∀ i j (a : WPSource.MappingClass W.referencePeripheral W.markingGroup),
        (a ≠ 1 ∨ i ≠ j) →
        Disjoint (BorderedWP.move _ _
          (J.family.action _ (oneBoundaryLengths_nonneg (N + 2) L hL.le)) a '' range (chart i))
          (range (chart j))) →
      (∀ i, OpeningForwardTwists
        (J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) L hL.le)) i (chart i)) →
      let D := actualFiniteWPDictionary W
      let l := oneBoundaryLengths (N + 2) L
      let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
        Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
        (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
          (decode (actualFiniteWPLabelledShapeCode i y))) ∧
        0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
        ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G (N + 2) L =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) := by
  choose chart hCont hi hGeom using exists_injective_opened_marked_cell J hL hN
  refine ⟨chart,hCont,hi,hGeom,?_⟩
  intro hSep hRead
  have hm (i : ActualFiniteWPLabelledShape N) :=
    opening_marked_angle_law W.fn _ i (chart i)
      (opening_cuff_readout_of_forward _ i (chart i) (hi i) (hRead i))
  exact opening_mixture_from_marked_cells J hL (by omega) chart
    (fun i => (hm i).1) hGeom hSep (fun i => (hm i).2)

end WP.V5.CuspOpening

end
