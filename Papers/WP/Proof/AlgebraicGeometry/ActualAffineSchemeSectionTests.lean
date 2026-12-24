import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Properties

/-! Detecting functions on the open sets of an actual affine scheme. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

/-- The actual pullbacks of a family of scheme maps jointly detect zero on every open. -/
def ActualSchemeSectionTests {S : Scheme.{u}} {ι : Type v} {T : ι → Scheme.{u}}
    (p : ∀ i, T i ⟶ S) : Prop :=
  ∀ (U : S.Opens) (a : Γ(S, U)), (∀ i, (p i).app U a = 0) → a = 0

private theorem affineScheme_basicOpen_zero {S : Scheme.{u}} [IsAffine S]
    {ι : Type v} {T : ι → Scheme.{u}} [∀ i, IsAffine (T i)]
    [∀ i, IsDomain Γ(T i, ⊤)] (p : ∀ i, T i ⟶ S)
    (h : ∀ a : Γ(S, ⊤), (∀ i, (p i).appTop a = 0) → a = 0)
    (r : Γ(S, ⊤)) (a : Γ(S, S.basicOpen r))
    (ha : ∀ i, (p i).app (S.basicOpen r) a = 0) : a = 0 := by
  classical
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj r a
  let w (i : ι) : Γ(S, ⊤) ⟶ Γ(T i, ⊤) := (p i).appLE ⊤ ⊤ le_rfl
  have hw (i : ι) : w i = (p i).appTop := (p i).appLE_eq_app (U := ⊤)
  have hCoeff (i : ι) :
      algebraMap Γ(T i, ⊤) Γ(T i, (T i).basicOpen (w i r))
        (w i b) = 0 := by
    let r₀ := w i r
    let V := (T i).basicOpen r₀
    let k : Γ(S, S.basicOpen r) →+* Γ(T i, V) :=
      IsLocalization.Away.map _ _ (w i).hom r
    have hkle : V ≤ (p i) ⁻¹ᵁ S.basicOpen r := by
      change (T i).basicOpen (w i r) ≤ _
      rw [hw, Scheme.preimage_basicOpen_top]
    have hmap : (p i).appLE (S.basicOpen r) V hkle = CommRingCat.ofHom k := by
      exact IsAffineOpen.appLE_eq_away_map (p i) (isAffineOpen_top S)
        (isAffineOpen_top (T i)) le_rfl r
    have hk : k a = 0 := by
      change (CommRingCat.ofHom k) a = 0
      rw [← hmap]
      simp [Scheme.Hom.appLE, ha i]
    have hk₀ : k (algebraMap _ _ b) = algebraMap _ _ (w i b) :=
      IsLocalization.map_eq _ _
    have hkb := congrArg k hb
    rw [map_mul, hk, zero_mul, hk₀] at hkb
    exact hkb.symm
  have hbr : b * r = 0 := h _ fun i => by
    rw [← hw i]
    let r₀ := w i r
    by_cases hr₀ : r₀ = 0
    · rw [map_mul, show w i r = 0 from hr₀, mul_zero]
    · have hinj : Function.Injective (algebraMap Γ(T i, ⊤) Γ(T i, (T i).basicOpen r₀)) :=
        IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hr₀)
      have hb₀ := hinj ((hCoeff i).trans (map_zero _).symm)
      rw [map_mul, hb₀, zero_mul]
  have hr := IsLocalization.Away.algebraMap_isUnit (S := Γ(S, S.basicOpen r)) r
  have hb₀ : algebraMap Γ(S, ⊤) Γ(S, S.basicOpen r) b = 0 := by
    apply hr.mul_left_inj.mp
    rw [zero_mul, ← map_mul, hbr, map_zero]
  apply (hr.pow n).mul_left_inj.mp
  rwa [zero_mul, hb]

/-- On an actual affine scheme, joint zero detection on global functions by affine
integral tests detects zero on every open after pulling back to the same tests. -/
theorem actualAffineSchemeSectionTests_of_appTop {S : Scheme.{u}} [IsAffine S]
    {ι : Type v} {T : ι → Scheme.{u}} [∀ i, IsAffine (T i)]
    [∀ i, IsDomain Γ(T i, ⊤)] (p : ∀ i, T i ⟶ S)
    (h : ∀ a : Γ(S, ⊤), (∀ i, (p i).appTop a = 0) → a = 0) :
    ActualSchemeSectionTests p := by
  classical
  intro U a ha
  let ι₀ := {r : Γ(S, ⊤) // S.basicOpen r ≤ U}
  let V (i : ι₀) := S.basicOpen i.1
  let j (i : ι₀) : V i ⟶ U := homOfLE i.2
  have hc : U ≤ ⨆ i : ι₀, V i := by
    intro x hx
    obtain ⟨_, ⟨r, rfl⟩, hx₀, hr⟩ := (Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen S)) hx
    exact Opens.mem_iSup.mpr ⟨⟨r, hr⟩, hx₀⟩
  refine TopCat.Sheaf.eq_of_locally_eq' S.sheaf V U j hc a 0 fun i => ?_
  rw [map_zero]
  apply affineScheme_basicOpen_zero p h i.1
  intro t
  have hn := (p t).naturality (j i).op
  change (S.presheaf.map (j i).op ≫ (p t).app (V i)) a = 0
  rw [hn, CommRingCat.comp_apply, ha t, map_zero]

/-- Chartwise section tests combine on an actual open cover. -/
theorem actualSchemeSectionTests_of_openCover {S : Scheme.{u}} (C : S.OpenCover)
    {ι : C.I₀ → Type v} {T : ∀ a, ι a → Scheme.{u}}
    (p : ∀ a i, T a i ⟶ C.X a) (hp : ∀ a, ActualSchemeSectionTests (p a)) :
    ActualSchemeSectionTests (fun (i : Sigma ι) => p i.1 i.2 ≫ C.f i.1) := by
  intro U s hs
  apply Scheme.OpenCover.ext_elem s 0 C
  intro a
  rw [map_zero]
  apply hp a
  intro i
  have h := hs ⟨a, i⟩
  rw [Scheme.Hom.comp_app] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves
