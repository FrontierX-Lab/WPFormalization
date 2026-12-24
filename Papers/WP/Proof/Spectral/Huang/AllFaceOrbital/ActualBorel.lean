import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.CanonicalSingletonFilling
import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.RawBorelReduction
import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.SingletonOrbitalReadout
import Papers.WP.Proof.Local.DisjointCarriers.SewnCoreCoordinates
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.ActualFiniteTypeRepresentations

/-! The original Huang filling statistic is measurable on the whole
fixed zero-pattern quotient. The actual conjugation from the selected
source point computes its value on the Borel raw deck group, so the
selection itself needs no measurable field. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.AllFaceOrbital

open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u, v, w} G)
  (N : NativeBorderedFamilySource Slices M)
  (h a k : ℕ) (st : WP.Stable h (a + k)) (Z : Set (Fin (a + k)))
  (sigma : Equiv.Perm (Fin (a + k))) (hSort : ∀ i, sigma i ∈ Z ↔ i.val < a)
  (d : FaceSourceSelection W0 h a k st Z sigma)
local notation "P₀" => (W0.typeData h (a + k) st).referencePeripheral

include N in
/-- Exact original raw-holonomy formula, with the selected model's actual
filling, physical lengths, and all inclusive positive repetitions. -/
theorem rawValue_eq_nativeFullCoreSingletonOrbital
    (t : TotalRepresentation P₀ Z) (f : ℝ → ℝ) (T : ℝ) :
    rawValue W0 h a k st Z sigma hSort d Slices M t f T =
      nativeFullCoreSingletonOrbital f T (totalRepresentedCoreGroup P₀ t) := by
  let U := totalRepresentedCoreGroup P₀ t
  let p := selectedPoint W0 h a k st Z sigma hSort d t
  let S := p.surface Slices M
  let C₀ := N.core p.genus p.cusps p.slots p.stable p.lengths p.positive p.representation
  have hGroup : U.val.val.group.map (MulAut.conj (d.conjugator t)).toMonoidHom =
      (markedImage p.representation).val.group := d.image_eq t
  let C : CoreCoordinateRealization S.model.surface U.val :=
    C₀.preconjugate (quotientGeometrySpecification U.val) (d.conjugator t) hGroup
  let R := (W0.typeData h (a + k) st).reference
  let q : FaithfulDiscreteRepresentation R := ⟨t.val.2,t.property.faithful,t.property.discrete⟩
  let e : Deck R.val ≃* Deck U.val := representedDeckEquiv R q
  have hR := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr hR
  let : Group.FG (Deck U.val) := Group.fg_of_surjective e.surjective
  have hFG : (Deck U.val).FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have hNC : ¬IsCyclic (Deck U.val) := by
    intro hC
    let := hC
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective e.toMonoidHom e.injective)
  exact (nativeFullCoreSingletonOrbital_eq_marked_sum U C S.boundary
    (marked_fullFilling_iff_componentCoreFull W0 C S.boundary hFG hNC) f T).symm

theorem actual_all_face_joint_borel_proof : ClassicalAllFaceJointBorelTarget W0 Slices M N := by
  intro h a k st hk Z sigma hSort d f T B hf
  let P := (W0.typeData h (a + k) st).referencePeripheral
  apply measurable_faceOrbital_of_rawValue W0 h a k st Z sigma hSort d Slices M N f T
  have hm := (measurable_nativeFullCoreSingletonOrbital f hf.2.2.1 T).comp
    (totalGroupMapBorel_proved P Z)
  have he : (fun t : TotalRepresentation P Z => rawValue W0 h a k st Z sigma hSort d
      Slices M t f T) = nativeFullCoreSingletonOrbital f T ∘
        (fun t => totalRepresentedCoreGroup P t) :=
    funext (fun t => rawValue_eq_nativeFullCoreSingletonOrbital W0 Slices M N
      h a k st Z sigma hSort d t f T)
  rw [he]
  exact hm

end WP.V5.AllFaceOrbital
