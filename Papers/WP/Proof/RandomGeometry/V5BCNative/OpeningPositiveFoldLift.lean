import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldGroup
import Papers.WP.Proof.Geometry.CuspOpeningAxisTransport

/-! A coherent lift of the same actual positive degree-one group, with
the literal signed target pairing and its exact physical length. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening

private def openingFoldGeneratorSL {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) : SL(2,ℝ) :=
  if v.val = rootVertex _ then openingMatrix d else
    let A := (QuotientGroup.mk_surjective (D.chart v.val)).choose
    A * leafTranslationSL * A⁻¹

private theorem openingFoldGeneratorSL_projects {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) :
    (QuotientGroup.mk (openingFoldGeneratorSL D d v):PSL2) = openingFoldGenerator D d v := by
  by_cases hv : v.val = rootVertex _
  · simp only [openingFoldGeneratorSL,openingFoldGenerator,ite_eq_left hv]
  · simp only [openingFoldGeneratorSL,openingFoldGenerator,ite_eq_right hv,QuotientGroup.mk_mul,
      QuotientGroup.mk_inv,(QuotientGroup.mk_surjective (D.chart v.val)).choose_spec,
      foldGenerator,leafTranslation]

private def openingFoldHomSL {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) :
    FreeGroup (OpeningFoldIndex t) →* SL(2,ℝ) :=
  FreeGroup.lift (openingFoldGeneratorSL D d)

private theorem openingFoldHomSL_projects {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (x : FreeGroup (OpeningFoldIndex t)) :
    (QuotientGroup.mk (openingFoldHomSL D d x):PSL2) = openingFoldHom D d x := by
  have h : (QuotientGroup.mk' (Subgroup.center (SL(2,ℝ)))).comp
      (openingFoldHomSL D d) = openingFoldHom D d := by
    ext v
    simp only [openingFoldHomSL,openingFoldHom,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact openingFoldGeneratorSL_projects D d v
  exact DFunLike.congr_fun h x

private theorem openingFoldHomSL_injective {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) : Function.Injective (openingFoldHomSL D d) := by
  intro x y h
  apply openingFoldHom_injective D hd
  rw [←openingFoldHomSL_projects,←openingFoldHomSL_projects,h]

private def openingFoldLiftEquivalence {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) : (openingFoldHomSL D d).range ≃* (openingFoldHom D d).range :=
  (MonoidHom.ofInjective (openingFoldHomSL_injective D hd)).symm.trans
    (MonoidHom.ofInjective (openingFoldHom_injective D hd))

private theorem openingFoldLiftEquivalence_projects {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) (g : (openingFoldHomSL D d).range) :
    (QuotientGroup.mk (g:SL(2,ℝ)):PSL2) = (openingFoldLiftEquivalence D d hd g:PSL2) := by
  change (QuotientGroup.mk (g:SL(2,ℝ)):PSL2) =
    openingFoldHom D d ((MonoidHom.ofInjective (openingFoldHomSL_injective D hd)).symm g)
  rw [←openingFoldHomSL_projects,MonoidHom.apply_ofInjective_symm]

/-- The actual group has a coherent SL lift using exactly the positive
target matrix and the original oriented conjugate folds. -/
def openingFoldCoherentLift {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) : SL2Lift (Deck (openingFoldSurfaceGroup D d hd)) where
  group := (openingFoldHomSL D d).range
  equivalence := openingFoldLiftEquivalence D d hd
  projects := openingFoldLiftEquivalence_projects D d hd

/-- The exact (O.3) target generator belongs to this same actual
opened group, with its literal SL sign. -/
theorem opened_target_generator_in_coherent_lift {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) :
    openingMatrix d ∈ (openingFoldCoherentLift D d hd).group := by
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  refine ⟨FreeGroup.of v,?_⟩
  simp [openingFoldHomSL,openingFoldGeneratorSL,v]

/-- On the literal opened group, the target pairing is hyperbolic and
has the specified positive translation length of the original chart. -/
theorem actual_opened_target_generator_length {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {L : ℝ} (hL : 0 < L) :
    let d := openingStrength L
    let l := openingFoldCoherentLift D d (openingStrength_pos hL).le
    ∃ γ : l.group, (γ:SL(2,ℝ)) = openingMatrix d ∧
      2 < |Matrix.trace (γ:SL(2,ℝ)).val| ∧ WP.Geometry.HyperbolicModel.Axial.translationLength γ.val = L := by
  exact ⟨⟨_,opened_target_generator_in_coherent_lift D _ (openingStrength_pos hL).le⟩,rfl,
    openingMatrix_hyperbolic (openingStrength_pos hL),openingMatrix_translationLength hL⟩

/-- Each actual retained fold is the corresponding free generator of
the new deck group, including the target along its new closed axis. -/
def openingFoldDeckElement {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) (v : OpeningFoldIndex t) : Deck (openingFoldSurfaceGroup D d hd) :=
  ⟨openingFoldGenerator D d v,⟨FreeGroup.of v,by simp [openingFoldHom]⟩⟩

/-- A single positive fold is primitive in the actual opened deck
group. Exponent sum in that generator rules out every proper power. -/
theorem actual_opened_fold_is_primitive {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (hd : 0 ≤ d) (v : OpeningFoldIndex t) :
    IsPrimitiveDeck (openingFoldSurfaceGroup D d hd) (openingFoldDeckElement D d hd v) := by
  let e : FreeGroup (OpeningFoldIndex t) →* Multiplicative ℤ :=
    FreeGroup.lift (fun w => Multiplicative.ofAdd (if w = v then 1 else 0))
  have hv : Multiplicative.toAdd (e (FreeGroup.of v)) = 1 := by simp [e]
  constructor
  · intro h
    have he : openingFoldHom D d (FreeGroup.of v) = openingFoldHom D d 1 := by
      simpa [openingFoldDeckElement,openingFoldHom] using congrArg Subtype.val h
    have hz : FreeGroup.of v = 1 := openingFoldHom_injective D hd he
    rw [hz,map_one] at hv
    exact (zero_ne_one : (0:ℤ) ≠ 1) hv
  · intro g n hn h
    obtain ⟨x,hx⟩ := g.property
    have hh : openingFoldHom D d (x^n) = openingFoldHom D d (FreeGroup.of v) := by
      rw [map_pow,hx]
      simpa [openingFoldDeckElement,openingFoldHom] using congrArg Subtype.val h
    have hX : x^n = FreeGroup.of v := openingFoldHom_injective D hd hh
    let k := Multiplicative.toAdd (e x)
    have hK : (n:ℤ)*k = 1 := by
      have he := congrArg (Multiplicative.toAdd ∘ e) hX
      simp only [Function.comp_apply,map_pow,hv] at he
      change n • k = (1:ℤ) at he
      rwa [nsmul_eq_mul] at he
    have hN : (2:ℤ) ≤ n := by exact_mod_cast hn
    by_cases hk : k ≤ 0
    · have hBad := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hN] : (0:ℤ) ≤ n) hk
      linarith only [hBad,hK]
    · have hK' : (1:ℤ) ≤ k := by omega
      have hBad := le_mul_of_one_le_right (by linarith only [hN] : (0:ℤ) ≤ n) hK'
      linarith only [hBad,hK,hN]

end WP.V5.Brownian.BC.OpeningHead
