import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodePencil
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalPrincipalFiniteFibrePowerBasis

/-! Local parameters on the curve control every finite quotient of an affine coordinate fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

theorem affine_local_quotient {X : Scheme.{0}} [JacobsonSpace X] {V : X.Opens}
    (hV : IsAffineOpen V) {B : Type} [CommRing B] [IsLocalRing B]
    (φ : Γ(X, V) →+* B) (hφ : Function.Surjective φ) :
    ∃ (x : X) (_ : IsClosed ({x} : Set X)) (hx : x ∈ V) (ρ : X.presheaf.stalk x →+* B),
      Function.Surjective ρ ∧ ∀ a, ρ (X.presheaf.germ V x hx a) = φ a := by
  let m := (maximalIdeal B).comap φ
  have hm : m.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hφ
  let z : PrimeSpectrum Γ(X, V) := ⟨m, hm.isPrime⟩
  let y := hV.isoSpec.inv z
  have hy : hV.primeIdealOf y = z := congrArg (fun f : Spec Γ(X, V) ⟶ Spec Γ(X, V) => f z)
    hV.isoSpec.inv_hom_id
  have hc : IsClosed ({(y.val : X)} : Set X) := by
    let _ : JacobsonSpace (Spec Γ(X,V)) :=
      JacobsonSpace.of_isOpenEmbedding hV.fromSpec.isOpenEmbedding
    have hz : z ∈ closedPoints (Spec Γ(X,V)) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mpr hm
    rw [← hy] at hz
    have hy' : y ∈ closedPoints V.toScheme := by
      rw [← hV.isoSpec.hom.isOpenEmbedding.preimage_closedPoints]
      exact hz
    rw [← V.ι.isOpenEmbedding.preimage_closedPoints] at hy'
    exact hy'
  let _ := (X.presheaf.germ V y.val y.property).hom.toAlgebra
  let _ : IsLocalization.AtPrime (X.presheaf.stalk y.val) (hV.primeIdealOf y).asIdeal :=
    hV.isLocalization_stalk y
  have hu (a : (hV.primeIdealOf y).asIdeal.primeCompl) : IsUnit (φ a) := by
    by_contra hn
    apply a.property
    exact (congrArg (fun I : Ideal Γ(X,V) => (a : Γ(X,V)) ∈ I)
      (congrArg PrimeSpectrum.asIdeal hy)).mpr hn
  let ρ : X.presheaf.stalk y.val →+* B := IsLocalization.lift hu
  have he (a) : ρ (X.presheaf.germ V y.val y.property a) = φ a :=
    IsLocalization.lift_eq hu a
  refine ⟨y.val,hc,y.property,ρ,?_,he⟩
  intro b
  obtain ⟨a, rfl⟩ := hφ b
  exact ⟨_,he a⟩


variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u
local notation "R" => actualPositivePowerPencilCoordinate O u

theorem Params.ratio {s : L 1} (h : Params p O u s) (hu : ∀ i j, IsUnit (u i j)) (t : L 1)
    (j : Nodes p) (hx : j.val ∈ D t) : ∃ w : X.presheaf.stalk j.val,
      maximalIdeal (X.presheaf.stalk j.val) =
        Ideal.span {X.presheaf.germ (D t) j.val hx (R t s), w} := by
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  have hi' : j.val ∈ O i := (frameOpen O u t i hi).2
  obtain ⟨w, hw⟩ := h j i hi'
  rw [← evalAt_section p O u j.val i hi', ← evalAt_ratio p O u j.val i hi' hu t s hx,
    span_pair_unit ((evalAt_unit_iff p O u j.val i hi' hu t).mpr hx)] at hw
  exact ⟨w,hw⟩

set_option maxHeartbeats 1200000 in
-- The chosen coordinate is a maximal ideal generator on each singular stalk.
theorem Params.powerBasis [IsAlgClosed K] [CharZero K] [LocallyOfFiniteType p]
    [IsLocallyNoetherian X] {s : L 1} (h : Params p O u s) (hu : ∀ i j, IsUnit (u i j))
    (t : L 1) (ht : IsAffineOpen (D t)) {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]
    (φ : Γ(X, D t) →+* B) (hφ : Function.Surjective φ) (c : K)
    (hc : φ (R t s) = algebraMap K B c) : Nonempty (PowerBasis K B) := by
  let _ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  let _ : IsArtinianRing B := IsArtinianRing.of_finite K B
  apply actualFiniteArtinianPowerBasis_of_localPrincipal
  intro i
  let T := Localization.AtPrime i.asIdeal
  let σ := algebraMap B T
  have hσ : Function.Surjective σ := IsArtinianRing.localization_surjective i.asIdeal.primeCompl T
  obtain ⟨x,hx,hV,ρ,hρ,he⟩ := affine_local_quotient ht (σ.comp φ) (hσ.comp hφ)
  by_cases hs : x ∈ actualSmoothLineLocus p
  · obtain ⟨w,hw⟩ := actualSmoothAt_closedPoint_maximalIdeal_isPrincipal p x hx
      ((actualSmoothLineLocus_mem_iff p x).mp hs)
    refine ⟨ρ w, ?_⟩
    change maximalIdeal T = Ideal.span {ρ w}
    rw [← map_maximalIdeal_of_surjective ρ hρ, hw, Ideal.map_span, Set.image_singleton]
  · obtain ⟨v,hv⟩ := h.ratio p O u hu t ⟨x,hs⟩ hV
    let a := X.presheaf.germ (D t) x hV (R t s)
    have ha : a ∈ maximalIdeal (X.presheaf.stalk x) := by
      rw [hv]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have he' : ρ a = σ (algebraMap K B c) := by
      unfold a
      rw [he, RingHom.comp_apply, hc]
    have hz : ρ a = 0 := by
      by_cases h0 : c = 0
      · rw [he',h0,map_zero,map_zero]
      have hm : ρ a ∈ maximalIdeal T := by
        rw [← map_maximalIdeal_of_surjective ρ hρ]
        exact Ideal.mem_map_of_mem ρ ha
      rw [he'] at hm
      exact (hm (((isUnit_iff_ne_zero.mpr h0).map (algebraMap K B)).map σ)).elim
    exact ⟨ρ v, actualLocalFibre_maximalIdeal_principal ρ hρ a v a hv
      (by rw [sub_self]; exact Ideal.zero_mem _) hz⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
