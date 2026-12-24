import Papers.WP.Proof.Spectral.Huang.TotalOrbital.Face

/-! A fixed finite boundary-label sorting records the actual zero pattern.
The source selection below contains only marked homomorphisms and literal
image-group conjugators; no measurability/statistic/result field is present. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set
namespace WP.V5.AllFaceOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- Actual positive-slot lengths after the fixed full boundary permutation. -/
def sortedSlots {a k:ℕ} {Z:Set (Fin (a+k))} (sigma:Equiv.Perm (Fin (a+k)))
    (L:LengthFace (a+k) Z) : Fin k→ℝ := fun i=>L.val (sigma (Fin.natAdd a i))

lemma sortedSlots_positive {a k:ℕ} {Z:Set (Fin (a+k))}
    (sigma:Equiv.Perm (Fin (a+k))) (hSort:∀i,sigma i∈Z↔i.val<a)
    (L:LengthFace (a+k) Z) (i:Fin k) : 0<sortedSlots sigma L i := by
  apply (L.property (sigma (Fin.natAdd a i))).2
  intro hz
  have hh:=(hSort (Fin.natAdd a i)).mp hz
  change a+i.val<a at hh
  omega

lemma sorted_vector {a k:ℕ} {Z:Set (Fin (a+k))}
    (sigma:Equiv.Perm (Fin (a+k))) (hSort:∀i,sigma i∈Z↔i.val<a)
    (L:LengthFace (a+k) Z) : L.val∘sigma=carrierBoundaryLengths a (sortedSlots sigma L) := by
  funext j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · have hz:L.val (sigma (Fin.castAdd k i))=0:=
      (L.property _).1 ((hSort _).mpr i.isLt)
    simpa only [Function.comp_apply,carrierBoundaryLengths,Fin.append_left] using hz
  · simp only [Function.comp_apply,carrierBoundaryLengths,Fin.append_right,sortedSlots]

/-- Pointwise SAME-G source data. A representation and conjugator for EACH
literal raw holonomy. This is NOT a measurable selector, WP map, observable,
orbital bound or statistical hypothesis. Its existence is proved separately. -/
structure FaceSourceSelection
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (h a k:ℕ) (st:WP.Stable h (a+k)) (Z:Set (Fin (a+k)))
    (sigma:Equiv.Perm (Fin (a+k))) where
  representation : ∀t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z,
    BorderedWP.MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral
      (carrierBoundaryLengths a (sortedSlots sigma t.val.1))
  conjugator : TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z→PSL2
  image_eq : ∀t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z,
    t.val.2.hom.range.map (MulAut.conj (conjugator t)).toMonoidHom=
      (markedImage (representation t)).val.group

end WP.V5.AllFaceOrbital
