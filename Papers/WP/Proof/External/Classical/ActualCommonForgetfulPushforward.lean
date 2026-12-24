import Papers.WP.Proof.External.Classical.ActualSignedForgetfulPairings
import Papers.WP.Proof.External.Classical.ActualGeometricPartitionTheory

/-! Single-mark pushforwards determine string, dilaton, and the whole mixed transform. -/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing

/-- The three degrees and the section relations refer to the same pushforward
and pullback on the original pair of supplied intersection rings. -/
def ForgetfulPushforwardData (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ g n, Stable g n →
    let B := D g n
    let C := D g (n + 1)
    ∃ (f : B.Carrier →+* C.Carrier) (p : C.Carrier →+ B.Carrier)
      (E : Fin n → C.Carrier),
      (∀ a, C.integral a = B.integral (p a)) ∧
      (∀ x a, p (x * f a) = p x * a) ∧
      p 1 = 0 ∧ p (C.psi 0) = (2 * (g : ℝ) - 2 + n) • (1 : B.Carrier) ∧
      p (C.psi 0 ^ 2) = B.kappa₁ ∧
      C.kappa₁ = f B.kappa₁ + C.psi 0 ∧
      (∀ i, p (E i) = 1) ∧
      (∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i) ∧
      (∀ i, E i * C.psi i.succ = 0) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∀ i, C.psi 0 * E i = 0)

variable (D : ∀ g n, DMClasses.{u} g n)

/-- Integration of each section correction and of the new cotangent
against an arbitrary pulled-back class. -/
theorem forgetfulSectionData_of_pushforward (h : ForgetfulPushforwardData D) :
    ForgetfulSectionData D := by
  intro g n hs
  obtain ⟨f, p, E, hI, hp, hz, hdeg, _, _, he, hold, hself, hdis, hnew⟩ := h g n hs
  refine ⟨f, E, hold, hself, hdis, hnew, ?_, ?_, ?_⟩
  · intro a
    have hfa : p (f a) = 0 := by
      simpa only [one_mul, hz, zero_mul] using hp 1 a
    rw [hI, hfa, map_zero]
  · intro i a
    rw [hI, hp, he, one_mul]
  · intro a
    rw [hI, hp, hdeg, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

/-- Pushforward of the square of the same cotangent gives the projection formula. -/
theorem kappaProjection_of_pushforward (h : ForgetfulPushforwardData D) :
    KappaProjection D := by
  apply kappaProjection_of_sections D
  intro g n hs
  obtain ⟨f, p, E, hI, hp, _, _, hk, hlog, _, hold, _, _, hnew⟩ := h g n hs
  exact ⟨f, p, E, hI, hp, hk, hlog, hold, hnew⟩

variable (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hsym : ∀ (g : ℕ) (d e : List ℤ), d.Perm e → geometricPsi D g d = geometricPsi D g e)
    (h : ForgetfulPushforwardData D) (hp : GeometricPartitionDVV D)

/-- At the supplied geometric classes the string and dilaton fields use the
same section data as the kappa transformation. -/
def geometricTheoryOfPushforward : PsiTheory :=
  let hs := forgetfulSectionData_of_pushforward D h
  geometricTheoryOfPartitions D h₀ h₁ hsym (geometricPsi_string D hs)
    (geometricPsi_dilaton D hs) hp

/-- There is no independent numerical theory or full mixed formula parameter. -/
def geometricRealizationOfPushforward :
    IntersectionRealization.{u} (geometricTheoryOfPushforward D h₀ h₁ hsym h hp) :=
  let hs := forgetfulSectionData_of_pushforward D h
  geometricRealizationOfPartitions D h₀ h₁ hsym (geometricPsi_string D hs)
    (geometricPsi_dilaton D hs) hp (kappaProjection_of_pushforward D h)

end WP.External.TopPairing
