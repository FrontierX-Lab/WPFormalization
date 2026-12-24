import Papers.WP.Proof.Local.ActualSignedFibre.Conjugacy
import Papers.WP.Proof.Local.ActualCutFibres.SourceDeck

/-! Literal signed tuple WP fibre integrals on the SAME original G measure,
using the existing complete source equivalence. No division by WP volume,
new model, own bound field or single-geodesic Huang fibre is used. Native
finite-cut correctness has a real consumer through the same-group dictionary.
Uniform signed WP integrability across this whole family remains separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal
universe u v w
namespace WP.V5.ActualSignedFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.Local.WordLines WP.V5.Local.JointSupport WP.V5.Local.TupleIntegral
open WP.V5.Local.SupportConjugation WP.V5.Local.CarrierIntegrability
open WP.V5.ActualCutFibres WP.V5.Spectral

/-- Signed integral on the ORIGINAL actual marking quotient. The proof of
well-definedness is the actual signed-frame integral transport above. Its
classical VALUE/TYPE dependencies are kept and audited, never erased. -/
def signedModuliFibre {Q : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Q.val n) (L : Fin n → ℝ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) : BorderedWP.Moduli P L → ℝ :=
  Quot.lift (fun rho => signedFibre (representedCoreGroup P L rho) R j f) (by
    intro rho sigma hmark
    obtain ⟨C,hC⟩ := markingOrbit_group_conjugacy P L rho sigma hmark
    exact signedFibre_conjugacy _ _ C hC R j f)

@[simp] theorem signedModuliFibre_toModuli {Q : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Q.val n) (L : Fin n → ℝ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) (rho : BorderedWP.MarkedRepresentation P L) :
    signedModuliFibre P L R j f (BorderedWP.toModuli rho)=
      signedFibre (representedCoreGroup P L rho) R j f := rfl

section SameG
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)
  (D : ClassicalBorderedTypeSource S)

def sameGSignedFibre (L : Fin n → ℝ) (hL : ∀ i, 0≤L i) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ) : G.Moduli g n L → ℝ :=
  signedModuliFibre S.referencePeripheral L R j f ∘ (D.toOriginal L hL).symm

@[simp] theorem sameGSignedFibre_toOriginal (L : Fin n → ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ)
    (X : BorderedWP.Moduli S.referencePeripheral L) :
    sameGSignedFibre S D L hL R j f (D.toOriginal L hL X)=
      signedModuliFibre S.referencePeripheral L R j f X := by
  simp [sameGSignedFibre]

/-- Exact pointwise link to the ORIGINAL native signed frame integral. The
only extra data are the existing NORMAL same-core coordinate realization
and literal source/core equality, never an asserted fibre equality or bound. -/
theorem sameGSignedFibre_eq_native (L : Fin n → ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ)
    (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (Y : G.Moduli g n L)
    (hY : D.toOriginal L hL (BorderedWP.toModuli rho)=Y)
    (N : QuotientSurface) (hN : DeckRegularity N)
    (hCore : N.domain=CoreCover.coreDomain (sourceDeck N)) (hi : (interior N.domain).Nonempty)
    (C : CoreCoordinateRealization N (BorderedWP.markedImage rho)) :
    sameGSignedFibre S D L hL R j f Y=
      ∫ fr, signedQuotientTupleSum (sourceGroup N hN) R j
        (relativeCoreSubset N (sourceGroup N hN) j)
        (relativeCoreSubset_invariant N hN hCore (sourceGroup N hN) rfl j) f fr
        ∂frameMeasure (sourceGroup N hN) := by
  rw [←hY,sameGSignedFibre_toOriginal,signedModuliFibre_toModuli]
  have hC : (representedCoreGroup S.referencePeripheral L rho).val.val.group.map
      (MulAut.conj C.coordinate).toMonoidHom=(sourceCoreGroup N hN hCore hi).val.val.group :=
    (sourceDeck_eq_of_core N (BorderedWP.markedImage rho) C).symm
  exact (signedFibre_conjugacy _ _ C.coordinate hC R j f).trans
    (signedFibre_eq_source_integral N hN hCore hi R j f)

/-- Whole original measure transport. It adds no integrability premise:
MeasurableEquiv transport preserves the genuine Bochner integral itself.
Finiteness/signed-part interchange across WP points is not asserted here. -/
theorem source_signed_integral (L : Fin n → ℝ) (hL : ∀ i, 0≤L i)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ) :
    (∫ X, sameGSignedFibre S D L hL R j f X ∂G.wpMeasure g n L)=
      ∫ Y, signedModuliFibre S.referencePeripheral L R j f Y ∂D.family.measure L hL := by
  have hm := (D.measure_preserving L hL).integral_comp
    (D.toOriginal L hL).measurableEmbedding (sameGSignedFibre S D L hL R j f)
  simpa only [sameGSignedFibre_toOriginal] using hm.symm
end SameG

section FibreDefinitions
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (Slices : ClassicalBorderedSlices W0)

/-- Literal source I_f^{h0,a,k}(x), with the ORIGINAL UNNORMALIZED G WP
measure, actual signed tuple/frame integrand and original K_R^j test.
Normal source data are explicit; no common actual WP instance is claimed. -/
def signedWPIntegral (h0 a k : ℕ) (hs : WP.Stable h0 (a+k)) (x : Fin k → ℝ)
    (hx : ∀ i, 0<x i) (R : ℝ) (j : ℕ) (f : WindowTuple R j → ℝ) : ℝ :=
  ∫ Y, sameGSignedFibre (W0.typeData h0 (a+k) hs) (Slices.typeSource h0 (a+k) hs)
    (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx)
    R j (extendWindowTest f) Y ∂G.wpMeasure h0 (a+k) (carrierBoundaryLengths a x)

def planarWPIntegral (a k : ℕ) (hs : WP.Stable 0 (a+k)) (x : Fin k → ℝ)
    (hx : ∀ i, 0<x i) (R : ℝ) (j : ℕ) (f : WindowTuple R j → ℝ) : ℝ :=
  signedWPIntegral W0 Slices 0 a k hs x hx R j f

/-- Source P=2*pi^2, with the INTEGER exponent -(a+k-3). There is no
truncated natural subtraction and no hidden normalization by WP volume. -/
def normalizedPlanarWPIntegral (a k : ℕ) (hs : WP.Stable 0 (a+k)) (x : Fin k → ℝ)
    (hx : ∀ i, 0<x i) (R : ℝ) (j : ℕ) (f : WindowTuple R j → ℝ) : ℝ :=
  (2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3))*planarWPIntegral W0 Slices a k hs x hx R j f

theorem signedWPIntegral_eq_source (h0 a k : ℕ) (hs : WP.Stable h0 (a+k))
    (x : Fin k → ℝ) (hx : ∀ i, 0<x i) (R : ℝ) (j : ℕ) (f : WindowTuple R j → ℝ) :
    signedWPIntegral W0 Slices h0 a k hs x hx R j f=
      ∫ Y, signedModuliFibre (W0.typeData h0 (a+k) hs).referencePeripheral
        (carrierBoundaryLengths a x) R j (extendWindowTest f) Y
        ∂(Slices.typeSource h0 (a+k) hs).family.measure (carrierBoundaryLengths a x)
          (carrier_lengths_nonnegative a x hx) :=
  source_signed_integral (W0.typeData h0 (a+k) hs) (Slices.typeSource h0 (a+k) hs)
    _ (carrier_lengths_nonnegative a x hx) R j (extendWindowTest f)
end FibreDefinitions
end WP.V5.ActualSignedFibre
