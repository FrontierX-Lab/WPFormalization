import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingStable

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

open PencilSlice.AffineLift NodeTensor

variable {A B E D K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E] [Field K]
    {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K


variable [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ) (hρ : ρ.comp σ = RingHom.id ℂ)
    (e : A) (he : e ≠ 0) (hm : e ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * e = 0)
    (hI : IsLocalRing.maximalIdeal A = Ideal.span ({e} : Set A))
local notation "J" => Ideal.span (singleton e : Set A)
local notation "R" => A ⧸ J
local notation "j₀" => sp (Ideal.Quotient.mk (J))

local notation "L" => Spec (CommRingCat.of ℂ)
local notation "U" => Spec (CommRingCat.of R)
local notation "T" => Spec (CommRingCat.of A)

variable {g n : ℕ}
    (u : Spec (CommRingCat.of ℂ) ≅ Spec (CommRingCat.of (A ⧸ Ideal.span {e})))
    (hu : u.hom ≫ sp (Ideal.Quotient.mk (Ideal.span {e})) = sp ρ)
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of (A ⧸ Ideal.span {e}))) g n)
    (z : Spec (CommRingCat.of ℂ) ⟶ F.prestable.curve)
    (hz : z ≫ F.prestable.projection = u.hom)
    (N : NodeNeighbourhood (F.prestable.projection ≫ u.inv) (z (IsLocalRing.closedPoint ℂ)))
local notation "q" => F.prestable.projection
local notation "c" => IsLocalRing.closedPoint ℂ

include hρ he hm hk hI hu hz N in
theorem smooth_pair {M W : F.prestable.curve.Opens} (hM : IsAffineOpen M) (hW : IsAffineOpen W)
    (hcov : M ⊔ W = ⊤) (hs : Smooth ((M ⊓ W : F.prestable.curve.Opens).ι ≫ q))
    (hzM : z c ∈ M) :
    ∃ (P : Scheme.{0}) (p : P ⟶ T) (f : F.prestable.curve ⟶ P),
      Flat p ∧ LocallyOfFiniteType p ∧ IsPullback f (q) p (j₀) ∧
      ¬ ∃ t, sp ρ ≫ t = z ≫ f ∧ t ≫ p = 𝟙 _ := by
  let := F.prestable.proper
  let := F.prestable.flat
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q)]; infer_instance⟩
  let : IsAffine M.toScheme := hM
  let : IsAffine W.toScheme := hW
  let : IsAffine (M ⊓ W : F.prestable.curve.Opens).toScheme := hM.inf hW
  obtain ⟨x,hx,_⟩ := actualEtale_lift_algebraicallyClosedPoint M.ι z ⟨_,hzM⟩ rfl
  have hn : Nonempty (NodeNeighbourhood ((M.ι ≫ q) ≫ u.inv) (x c)) := by
    rw [Category.assoc]
    apply nodeNeighbourhood_openImmersion
    rw [← Scheme.Hom.comp_apply,hx]
    exact N
  obtain ⟨X',p,a,_,_,_,ha,hn'⟩ := affine_smoothing σ ρ hρ e he hm hk hI u hu (M.ι ≫ q)
    (PencilSlice.open_nodal F M) x (by rw [← Category.assoc,hx,hz]) hn.some
  obtain ⟨Y',r,b,_,_,_,hb⟩ := affine_lifting σ ρ hρ e he hm hk
    (W.ι ≫ q) (PencilSlice.open_nodal F W)
  obtain ⟨P,p',f,hf,hf',hp,⟨w,hw,hw',hw''⟩,_⟩ :=
    PencilSlice.ArtinGlue.glue_overlap_charts he (hk e hm) hk hcov ha hb
  refine ⟨P,p',f,hf,hf',hp,?_⟩
  rintro ⟨t,ht,ht'⟩
  rw [← hx,Category.assoc,hw'',← Category.assoc x] at ht
  have hr : Set.range t ⊆ Set.range w := by
    let : Subsingleton ↥(T) := Ring.KrullDimLE.subsingleton_primeSpectrum A
    rintro _ ⟨l,rfl⟩
    rw [show l = sp ρ c from Subsingleton.elim _ _]
    exact ⟨_,congrArg (fun m => m c) ht.symm⟩
  let v := IsOpenImmersion.lift w t hr
  have hv : v ≫ w = t := IsOpenImmersion.lift_fac _ _ _
  apply hn'
  exact ⟨v,(cancel_mono w).mp (by rw [Category.assoc,hv,ht]),
    by rw [← hw',← Category.assoc,hv,ht']⟩

include hρ he hm hk hI hu hz N in
theorem smooth_global :
    ∃ (G : StableMarkedCurveFamily T g n) (b : F.prestable.curve ⟶ G.prestable.curve),
      IsPullback b (q) G.prestable.projection (j₀) ∧
      (∀ i, F.prestable.marks i ≫ b = j₀ ≫ G.prestable.marks i) ∧
      ¬ ∃ t, sp ρ ≫ t = z ≫ b ∧ t ≫ G.prestable.projection = 𝟙 _ := by
  have hsur : Function.Surjective ρ := fun x => ⟨σ x,DFunLike.congr_fun hρ x⟩
  have hh := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hsur)
  let a := Ideal.Quotient.lift (J) ρ (show J ≤ RingHom.ker ρ by rw [hh,hI])
  have ha : Function.Surjective a :=
    fun x => ⟨Ideal.Quotient.mk (J) (σ x), DFunLike.congr_fun hρ x⟩
  let : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)).trans_lt
      (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let : IsLocalRing R :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (J)) Ideal.Quotient.mk_surjective
  obtain ⟨M,W,hM,hW,hcov,hS⟩ := PencilSlice.ArtinGlue.artin_opens a ha F
  have hs : Smooth ((M ⊓ W : F.prestable.curve.Opens).ι ≫ q) := by
    rw [← F.prestable.curve.homOfLE_ι (show M ⊓ W ≤ W from inf_le_right), Category.assoc]
    infer_instance
  have hz' : z c ∈ M ∨ z c ∈ W := by
    change z c ∈ M ⊔ W
    rw [hcov]; trivial
  have hs' : (J) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two,hk e hm]
  obtain ⟨P,p,b,_,_,h,h'⟩ := hz'.elim
    (smooth_pair σ ρ hρ e he hm hk hI u hu F z hz N hM hW hcov hs)
    (smooth_pair σ ρ hρ e he hm hk hI u hu F z hz N hW hM ((sup_comm _ _).trans hcov)
      (by rw [inf_comm]; exact hs))
  exact PencilSlice.lift_smoothing hs' σ ρ hρ F h (sp ρ) z h'

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
