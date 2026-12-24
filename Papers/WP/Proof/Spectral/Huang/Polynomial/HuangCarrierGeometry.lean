import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects
import Papers.WP.Proof.Spectral.Huang.RawUpper.SeparatingTailDefinitions

/-! One classical same-context interface for Huang's exact WP disintegration.
The fields are intrinsic surface realizations, measurability/integrability and
the EXACT raw identity of Huang v1 (3.18),(3.29),(3.41). They contain no tail
bound, remainder bound, critical envelope, spectral count or spectral law.
In particular this interface is not inferred from a bare length catalog. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open Finset MeasureTheory Set Real

def huangNonseparatingKernel {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (x : ℝ) : ℝ :=
  wpVolume G (g - 1) (n + 2) (Fin.append (fun _ => 0) (fun _ : Fin 2 => x)) /
    cuspVolume G g n

def huangSimpleIntegral {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ ℓ in Ioi 0, ∑' j : ℕ,
    (ℓ ^ 2 * f (((j + 1 : ℕ) : ℝ) * ℓ) /
      (2 * sinh (((j + 1 : ℕ) : ℝ) * ℓ / 2))) *
        (huangNonseparatingKernel G g n ℓ + orderedSeparatingTail G g n 0 ℓ)

abbrev HuangCarrierTypes (T : ℝ) :=
  {q : Fin (⌊2 * T / Real.pi⌋₊ + 3) × Fin (⌊2 * T / Real.pi⌋₊ + 3) ×
      Fin (⌊2 * T / Real.pi⌋₊ + 3) //
    1 ≤ (q.2.2 : ℕ) ∧ WP.Stable q.1 (q.2.1 + q.2.2) ∧
      carrierComplexity q.1 q.2.1 q.2.2 ≤ ⌊2 * T / Real.pi⌋₊}

/-- All realizations and formulas refer to the same original G,H, including
G's actual normalized WP measure and G's actual boundary-volume fibers.
This is an explicitly conditional Stage 1 classical geometry input.

Sources: Huang arXiv:2611.01477v1 §§3.1,3.3–3.5, especially (3.18),(3.23),
(3.29),(3.41). `FullFilling` is the existing disk/boundary-cylinder/cusp-cylinder
complement predicate, not an arbitrary new predicate named "filling". -/
structure HuangCarrierGeometry {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) where
  ambient : AmbientRealization H
  complete_domain : ∀ g n X, (ambient.model g n X).surface.domain = univ
  simple_iff : ∀ g n X (γ : H.Primitive g n X),
    H.simple γ ↔ SimpleTrace (ambient.model g n X) (ambient.primitiveEquiv g n X γ)
  bordered : HuangBorderedModuliFamily.{u,v,w} G
  orbital_integrable : ∀ (g n : ℕ), 3 ≤ g → ∀ (f : ℝ → ℝ) (T B : ℝ),
    HuangTest f T B → Integrable (fun X => huangPrimitiveOrbital H X f T) (wpProbability G g n)
  /-- The printed carrier integrals have a stable exterior and positive physical slots. -/
  fibre_integrable : ∀ (h a k : ℕ) (hs : WP.Stable h (a + k)), 1 ≤ k → ∀ (x : Fin k → ℝ)
    (hx : ∀ i, 0 < x i) (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
      Integrable (fun X => huangFillingOrbital (bordered.realize h a k hs x hx X) f T)
        (G.wpMeasure h (a + k) (carrierBoundaryLengths a x))
  fibre_measurable : ∀ (h a k : ℕ) (hs : WP.Stable h (a + k))
    (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
      Measurable (fun x => huangCarrierFibre G bordered h a k hs x f T)
  exact_orbital_formula : ∀ (g n : ℕ), 3 ≤ g → ∀ (f : ℝ → ℝ) (T B : ℝ),
    HuangTest f T B → T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2) →
      huangOrbitalExpectation G H g n f T = huangSimpleIntegral G g n f +
        ∑ q : HuangCarrierTypes T,
          huangCarrierIntegral G bordered g n q.val.1 q.val.2.1 q.val.2.2
            q.property.2.1 f T

end WP.V5.Spectral
