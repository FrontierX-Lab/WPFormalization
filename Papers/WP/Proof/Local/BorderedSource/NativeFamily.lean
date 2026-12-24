import Papers.WP.Proof.Local.BorderedSource.JointSource
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! SAME-G/SAME-native-model ordinary realization. No source existence is
asserted. Native021/F_s, FullFilling transport, carrier classification,
symmetry, decorated MI and all paper estimates remain separate own goals. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.External WP.V5.Spectral
open WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}

/-- Full fixed-L source and coherent ordinary joint regularity for each fixed
zero-pattern face. It carries no T.cut, MI orbit, class or symmetry field. -/
structure ClassicalBorderedSlices (W0 : ClassicalWPSource B0) where
  typeSource : ∀ (g n : ℕ) (hs : WP.Stable g n),
    ClassicalBorderedTypeSource (W0.typeData g n hs)
  joint : ∀ (g n : ℕ) (hs : WP.Stable g n) (Z : Set (Fin n)),
    JointBorderedTypeSource (typeSource g n hs) Z

lemma carrier_lengths_nonnegative (a : ℕ) {k : ℕ} (x : Fin k→ℝ)
    (hx : ∀ i, 0<x i) : ∀ i, 0 ≤ carrierBoundaryLengths a x i := by
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · unfold carrierBoundaryLengths
    simpa only [Fin.append_left] using (le_rfl : (0:ℝ) ≤ 0)
  · unfold carrierBoundaryLengths
    simpa only [Fin.append_right] using (le_of_lt (hx j))

/-- The exact original G point assigned by the actual same-labelled moduli
class. There is no free decoder from a chosen representative collection. -/
def nativeSourcePoint {W0 : ClassicalWPSource B0} (D : ClassicalBorderedSlices W0)
    (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k→ℝ) (hx : ∀ i, 0<x i)
    (rho : BorderedWP.MarkedRepresentation (W0.typeData h (a+k) hs).referencePeripheral
      (carrierBoundaryLengths a x)) : G.Moduli h (a+k) (carrierBoundaryLengths a x) :=
  (D.typeSource h (a+k) hs).toOriginal (carrierBoundaryLengths a x)
    (carrier_lengths_nonnegative a x hx) (BorderedWP.toModuli rho)

def nativeAt {W0 : ClassicalWPSource B0} (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k→ℝ) (hx : ∀ i, 0<x i)
    (rho : BorderedWP.MarkedRepresentation (W0.typeData h (a+k) hs).referencePeripheral
      (carrierBoundaryLengths a x)) : HuangBorderedSurface.{u,w} h a k x :=
  M.realize h a k hs x hx (nativeSourcePoint D h a k hs x hx rho)

/-- Equality of an actual native boundary deck class with the labelled
peripheral generator. Unoriented primitive classes allow conjugacy/inversion;
no finite orbit index or carrier symmetry group is supplied. -/
def SameBoundaryDeckClass (S : QuotientSurface.{u}) (b : DeckIsometry) (p : PSL2) : Prop :=
  ∃ d : S.Γ, b=d.val*pslToIsometryHom p*d.val⁻¹ ∨
    b=d.val*pslToIsometryHom p⁻¹*d.val⁻¹

/-- Universal SAME-native finite-core source dictionary. Cusp labels are
induced from the SAME rho's literal zero-labelled parabolic generators. This
alone does NOT provide normalized cusp tails or actual cut/end incidence. -/
structure NativeBorderedFamilySource {W0 : ClassicalWPSource B0}
    (D : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G) where
  core : ∀ (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k→ℝ) (hx : ∀ i, 0<x i)
    (rho : BorderedWP.MarkedRepresentation (W0.typeData h (a+k) hs).referencePeripheral
      (carrierBoundaryLengths a x)),
      CoreCoordinateRealization (nativeAt D M h a k hs x hx rho).model.surface
        (BorderedWP.markedImage rho)
  boundary_labels : ∀ (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k→ℝ) (hx : ∀ i, 0<x i)
    (rho : BorderedWP.MarkedRepresentation (W0.typeData h (a+k) hs).referencePeripheral
      (carrierBoundaryLengths a x)) (i : Fin k),
    let N:=nativeAt D M h a k hs x hx rho
    let C:=core h a k hs x hx rho
    SameBoundaryDeckClass N.model.surface
      ((N.model.curves.representative (N.boundary.curve (N.boundaryIndex i))).deck:DeckIsometry)
      (C.coordinate*rho.val.hom ((W0.typeData h (a+k) hs).referencePeripheral.generator (Fin.natAdd a i))*C.coordinate⁻¹)

/-- Minimal conditional actual bordered-WP source, with existence and all
common realizations deliberately left unconstructed. The actual old G/M are
parameters; no assertion that every weak volume/model record admits this data. -/
structure ClassicalBorderedWPSource (W0 : ClassicalWPSource B0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) where
  slices : ClassicalBorderedSlices W0
  native : NativeBorderedFamilySource slices M

end WP.V5.Local.BorderedSource
