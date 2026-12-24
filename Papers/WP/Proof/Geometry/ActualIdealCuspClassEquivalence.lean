import Papers.WP.Proof.Geometry.ActualPrimitiveIdealCycle
import Papers.WP.Proof.Geometry.ActualTruncatedBoundaryIncidence
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Matrix
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicGaussBonnet

/-- A genuine nontrivial signed unipotent has exactly its original ideal fixed pole. -/
theorem signed_unipotent_klein_fixed_unique (q : ℝ) (hq : q ≠ 0) (A : SL(2, ℝ))
    (hA : A = unipotent q ∨ A = -unipotent q) (w : ℂ) (hw : ‖w‖ ≤ 1)
    (hfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) w = w) : w = Complex.I := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hd : kleinActionDenom g w ≠ 0 :=
    (kleinActionDenom_pos_closed g w (by simpa using hw)).ne'
  change kleinAction g w = w at hfix
  have he : kleinActionNumer g w = kleinActionDenom g w • w := by
    have h := congrArg (fun z : ℂ => kleinActionDenom g w • z) hfix
    simpa only [kleinAction, fractionalAffine, smul_smul, mul_inv_cancel₀ hd, one_smul]
      using h
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  have hcoeff (i j : Fin 2) : g i j = A i j := rfl
  dsimp only [kleinActionNumer, kleinActionDenom] at hre him
  simp_rw [hcoeff] at hre him
  have hneg (S : SL(2, ℝ)) (i j : Fin 2) : (-S) i j = -(S i j) := rfl
  rcases hA with rfl | rfl
  all_goals try simp_rw [hneg] at hre him
  all_goals
    norm_num [unipotent, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow] at hre him
  all_goals
    have hy : w.im = 1 := by
      by_contra hn
      have hm : 2 * q * w.re + q ^ 2 * (1 - w.im) = 0 := by
        apply (mul_eq_zero.mp (show (2 * q * w.re + q ^ 2 * (1 - w.im)) *
            (w.im - 1) = 0 by nlinarith [him])).resolve_right
        exact sub_ne_zero.mpr hn
      have hmx := congrArg (fun r : ℝ => r * w.re) hm
      have hz : q * (1 - w.im) = 0 := by nlinarith [hre, hmx]
      have hh := (mul_eq_zero.mp hz).resolve_left hq
      exact hn (by linarith)
    have hx : w.re = 0 := by
      have hh := (Complex.sq_norm w)
      have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      rw [Complex.normSq_apply, hy] at hh
      nlinarith [sq_nonneg w.re]
    exact Complex.ext (by simpa using hx) (by simpa using hy)

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicCusps

/-- Unique original fixed pole in an arbitrary genuine signed frame. -/
theorem framed_parabolic_klein_fixed_unique (P A : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (w : ℂ) (hw : ‖w‖ ≤ 1)
    (hfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) w = w) :
    w = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P
  let v := kleinAction g⁻¹ w
  have hwB : w ∈ closedBall (0 : ℂ) 1 := by simpa using hw
  have hvB : v ∈ closedBall (0 : ℂ) 1 := kleinAction_maps_closedDisk g⁻¹ hwB
  have hrestore : kleinAction g v = w := by
    simpa only [v, inv_inv] using kleinAction_inv_closedDisk g⁻¹ hwB
  have hmap : Matrix.SpecialLinearGroup.mapGL ℝ (inFrame P A) =
      g⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ A * g := by simp [inFrame, g]
  have hvfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (inFrame P A)) v = v := by
    rw [hmap, kleinAction_mul_closed _ _ hvB, hrestore,
      kleinAction_mul_closed _ _ hwB, hfix]
  have hvi := signed_unipotent_klein_fixed_unique q hq (inFrame P A) hform v
    (by simpa using hvB) hvfix
  rw [hvi] at hrestore
  exact hrestore.symm

theorem klein_conjugate_fixes (a b : SL(2, ℝ)) (w : ℂ)
    (hw : w ∈ closedBall (0 : ℂ) 1)
    (hb : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ b) w = w) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a * b * a⁻¹))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ a) w) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ a) w := by
  have hAw := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ a) hw
  rw [slKleinAction_mul_closed _ _ hAw, map_inv,
    kleinAction_inv_closedDisk _ hw, slKleinAction_mul_closed _ _ hw, hb]

/-- Exact actual cusp-class equality is exact actual deck-orbit equality of the poles. -/
theorem primitive_cuspClass_eq_iff_pole_orbit (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ η : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (hη : η ∈ primitiveParabolics Γ)
    (P Q : SL(2, ℝ)) (q r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hP : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hQ : inFrame Q η = unipotent r ∨ inFrame Q η = -unipotent r) :
    (Quotient.mk (parabolicCuspSetoid Γ) ⟨γ, hγ⟩ : ParabolicCuspClass Γ) =
        Quotient.mk (parabolicCuspSetoid Γ) ⟨η, hη⟩ ↔
      ∃ a : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I := by
  let u := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I
  let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
  have hu : u ∈ closedBall (0 : ℂ) 1 :=
    kleinAction_maps_closedDisk _ (by simp)
  have hγfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) u = u :=
    (cusp_boundary_stabilizer_iff Γ γ hγ P q hq hP γ).mpr ⟨1, by simp⟩
  constructor
  · intro he
    obtain ⟨a, ha | ha⟩ := (parabolicCuspClass_eq_iff Γ ⟨γ, hγ⟩ ⟨η, hη⟩).mp he
    · change η = a * γ * a⁻¹ at ha
      refine ⟨a, framed_parabolic_klein_fixed_unique Q η r hr hQ _ ?_ ?_⟩
      · simpa using kleinAction_maps_closedDisk
          (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ))) hu
      · rw [ha, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        exact klein_conjugate_fixes a γ u hu hγfix
    · change η = a * γ⁻¹ * a⁻¹ at ha
      have hγif : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ⁻¹ : SL(2, ℝ))) u = u :=
        (cusp_boundary_stabilizer_iff Γ γ hγ P q hq hP γ⁻¹).mpr ⟨-1, by simp⟩
      refine ⟨a, framed_parabolic_klein_fixed_unique Q η r hr hQ _ ?_ ?_⟩
      · simpa using kleinAction_maps_closedDisk
          (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ))) hu
      · rw [ha, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
        exact klein_conjugate_fixes a γ⁻¹ u hu hγif
  · rintro ⟨a, ha⟩
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ))) u = v at ha
    let β : Γ := a * γ * a⁻¹
    have hβfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (β : SL(2, ℝ))) v = v := by
      rw [← ha]
      exact klein_conjugate_fixes a γ u hu hγfix
    obtain ⟨n, hn⟩ := (cusp_boundary_stabilizer_iff Γ η hη Q r hr hQ β).mp hβfix
    have hβne : β ≠ 1 := by
      intro hb
      exact hγ.1 ((MulAut.conj a).injective (by simpa [β, MulAut.conj_apply] using hb))
    have hp := primitive_conjugate a γ hγ.2.2
    apply (parabolicCuspClass_eq_iff Γ ⟨γ, hγ⟩ ⟨η, hη⟩).mpr
    refine ⟨a, ?_⟩
    rcases primitive_zpow_exponent η β hβne hp n hn with h | h
    · exact Or.inl (by simpa only [h, zpow_one] using hn.symm)
    · have hh := congrArg Inv.inv hn
      exact Or.inr (by
        simpa only [β, h, _root_.zpow_neg_one, _root_.mul_inv_rev, inv_inv, mul_assoc]
          using hh.symm)

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)

/-- The original ideal vertices modulo the original minimal vertex-cycle relation. -/
def actualIdealNuSetoid : Setoid (ActualIdealIndex Γ o F hD) :=
  (Equiv.Perm.SameCycle.setoid (actualVertexCycle Γ hf o F hD)).comap Subtype.val

abbrev ActualIdealNuQuotient := Quotient (actualIdealNuSetoid Γ hf o F hD)

variable (γ : ActualIdealIndex Γ o F hD → Γ)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)

def actualIdealParabolicClass (i : ActualIdealIndex Γ o F hD) : ParabolicCuspClass Γ :=
  Quotient.mk (parabolicCuspSetoid Γ) ⟨γ i, hprim i⟩

include hf hq hform hpole in
/-- No primitive/class identification is assumed: the actual period word fixes the pole,
so the actual boundary stabilizer identifies it with a power of this joint primitive. -/
theorem actualIdealParabolicClass_eq_iff_cycle (i j : ActualIdealIndex Γ o F hD) :
    actualIdealParabolicClass Γ o F hD γ hprim i =
        actualIdealParabolicClass Γ o F hD γ hprim j ↔
      (actualVertexCycle Γ hf o F hD).SameCycle i.val j.val := by
  have he := primitive_cuspClass_eq_iff_pole_orbit Γ (γ i) (γ j) (hprim i) (hprim j)
    (P i) (P j) (q i) (q j) (hq i) (hq j) (hform i) (hform j)
  change actualIdealParabolicClass Γ o F hD γ hprim i =
    actualIdealParabolicClass Γ o F hD γ hprim j ↔ _ at he
  rw [← hpole i, ← hpole j] at he
  rw [he]
  let W := actualVertexWord Γ hf o F hD i.val (actualVertexPeriod Γ hf o F hD i.val)
  have hW : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (W : SL(2, ℝ)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I := by
    rw [← hpole i]
    exact actualVertexCycle_word_fixes_vertex Γ hf o F hD i.val
  obtain ⟨n, hn⟩ :=
    (cusp_boundary_stabilizer_iff Γ (γ i) (hprim i) (P i) (q i) (hq i) (hform i) W).mp hW
  have hWform := signed_inFrame_zpow (P i) (γ i) (q i) (hq i) (hform i) n
  rw [← Subgroup.coe_zpow, ← hn] at hWform
  constructor
  · intro horbit
    obtain ⟨k, _hk, heq⟩ := (actual_ideal_orbit_iff_cycle Γ hf o F hD i.val
      (P i) (hpole i) ((n : ℝ) * q i) hWform j.val).mp horbit
    exact ⟨(k : ℤ), by simpa only [zpow_natCast, Equiv.Perm.coe_pow] using heq⟩
  · intro hcycle
    obtain ⟨k, hk⟩ := hcycle.exists_nat_pow_eq
    refine ⟨actualVertexWord Γ hf o F hD i.val k, ?_⟩
    have hh := actualVertexWord_action Γ hf o F hD i.val k
    simpa only [← Equiv.Perm.coe_pow, hk] using hh

variable (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 4)
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

include hform hδ hsmall hcut in
/-- Every actual primitive cusp is represented by an original ideal vertex. The proof
uses full Dirichlet projection surjectivity and the exact actual cap decomposition. -/
theorem actualIdealParabolicClass_surjective :
    Function.Surjective (actualIdealParabolicClass Γ o F hD γ hprim) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro η
  obtain ⟨p, hp⟩ := cuspRegion_nonempty Γ δ hδ hsmall η.val η.property
  obtain ⟨z, hzD, hzp⟩ := projection_dirichletCell_surjective Γ o p
  have hthin : p ∈ parabolicThinPart Γ δ := by
    rw [parabolicThinPart_eq_cuspClassRegions]
    exact mem_iUnion.mpr ⟨Quotient.mk _ η, hp⟩
  have hznot : z ∉ actualTruncatedCell Γ o δ := by
    intro hz
    have hcore : OrbitSurface.projection Γ z ∈ deepParabolicTruncation Γ δ := hz.2
    rw [hzp] at hcore
    exact hcore hthin
  have hcap : z ∈ ⋃ i : ActualIdealIndex Γ o F hD,
      {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im} := by
    by_contra hh
    exact hznot (hcut ▸ ⟨hzD, hh⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcap
  have hpγ : p ∈ cuspRegion Γ δ (γ i) :=
    ⟨z, (mem_displacementRegion_iff_actual_height (P i) (γ i) (q i) δ hδ (hform i) z).mpr
      hi, hzp⟩
  refine ⟨i, ?_⟩
  exact (parabolicCuspClass_eq_iff Γ ⟨γ i, hprim i⟩ η).mpr
    (primitive_conjugate_of_cuspRegion_inter Γ δ hsmall (γ i) η.val (hprim i)
      η.property p hpγ hp)

/-- Descent of the actual primitive class map along the original ν relation. -/
def actualIdealNuToCuspClass : ActualIdealNuQuotient Γ hf o F hD → ParabolicCuspClass Γ :=
  Quotient.lift (actualIdealParabolicClass Γ o F hD γ hprim) fun i j hij =>
    (actualIdealParabolicClass_eq_iff_cycle Γ hf o F hD γ P q hprim hq hform hpole i j).mpr hij

/-- Genuine original ideal-cycle quotient, bijective with all actual cusp classes. -/
def actualIdealNuCuspClassEquiv : ActualIdealNuQuotient Γ hf o F hD ≃ ParabolicCuspClass Γ :=
  Equiv.ofBijective (actualIdealNuToCuspClass Γ hf o F hD γ P q hprim hq hform hpole) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro i j hij
      exact Quotient.sound
        ((actualIdealParabolicClass_eq_iff_cycle Γ hf o F hD γ P q hprim hq hform hpole i j).mp
          hij)
    · intro c
      obtain ⟨i, hi⟩ := actualIdealParabolicClass_surjective Γ o F hD γ P q hprim hform
        δ hδ hsmall hcut c
      exact ⟨Quotient.mk _ i, hi⟩)

@[simp] theorem actualIdealNuCuspClassEquiv_mk (i : ActualIdealIndex Γ o F hD) :
    actualIdealNuCuspClassEquiv Γ hf o F hD γ P q hprim hq hform hpole δ hδ hsmall hcut
      (Quotient.mk _ i) = actualIdealParabolicClass Γ o F hD γ hprim i := rfl

include hf in
/-- The normal producer has only the original group/finite-area/Dirichlet premises.
One original retained-arcs joint supplies the primitive frames and actual exact cut. -/
theorem nonempty_actualIdealNuCuspClassEquiv
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    Nonempty (ActualIdealNuQuotient Γ hf o F hD ≃ ParabolicCuspClass Γ) := by
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, _, hδe, hγ, hcut, _, _, _, _, _⟩ :=
    exists_actual_retained_side_arcs Γ o F hD hf ho 1 (by norm_num)
  let hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hγ i).1).1
  exact ⟨actualIdealNuCuspClassEquiv Γ hf o F hD γ P q hprim hq (fun i => (hγ i).2)
    hpole δ hδ (by linarith) hcut⟩

end WP.Geometry.HyperbolicDirichlet
