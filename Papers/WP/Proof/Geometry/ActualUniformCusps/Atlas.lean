import Papers.WP.Proof.Geometry.ActualUniformCusps.Bands

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.UniformCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)

/-- Constructed uniform actual cusp atlas. The original group, signed
period-one generators, frames and labels are all retained. Compactness,
injection and disjointness are proved from the SAME original source. -/
def normalizedAtlas (e:ℝ) (he:0<e) (hes:e≤1/4):Cusps.CuspAtlas C.lift.group where
  count:=C.atlas.count
  scaling:=C.atlas.scaling
  generator:=C.atlas.generator
  positiveSign:=C.atlas.positiveSign
  conjugacy:=C.atlas.conjugacy
  stabilizer:=C.atlas.stabilizer
  periodOne:=C.atlas.periodOne
  height:=fun _=>uniformHeight e
  height_pos:=fun _=>uniform_height_pos e he
  injective:=fun j=>uniform_tail_injective C j e he hes
  disjoint:=fun i j hij=>uniform_tails_disjoint C e he hes i j hij
  core:=uniformCore C e he
  compact_core:=uniform_core_compact C e he
  exterior:=by
    change Set.univ\(⋃j:Fin C.atlas.count,range (uniformTail C j e he))ᶜ=
      ⋃j:Fin C.atlas.count,range (uniformTail C j e he)
    ext p
    simp only [Set.mem_sdiff,Set.mem_univ,Set.mem_compl_iff,not_not,true_and]

/-- This is a new genuine normal source geometry on the SAME group. No
expected count, regularization estimate, norm or spectral field is added. -/
def normalizedLabelled (e:ℝ) (he:0<e) (hes:e≤1/4):LabelledCuspGeometry Gamma n where
  lift:=C.lift
  discrete:=C.discrete
  free:=C.free
  atlas:=normalizedAtlas C e he hes
  labels:=C.labels
  peripheral:=C.peripheral
  generator_eq:=C.generator_eq

lemma normalized_same_lift (e:ℝ) (he:0<e) (hes:e≤1/4):
    (normalizedLabelled C e he hes).lift=C.lift:=rfl

lemma normalized_same_peripheral (e:ℝ) (he:0<e) (hes:e≤1/4):
    (normalizedLabelled C e he hes).peripheral=C.peripheral:=rfl

lemma normalized_same_labels (e:ℝ) (he:0<e) (hes:e≤1/4):
    (normalizedLabelled C e he hes).labels=C.labels:=rfl

lemma normalized_same_generator_and_frame (e:ℝ) (he:0<e) (hes:e≤1/4) (j:Fin C.atlas.count):
    (normalizedLabelled C e he hes).atlas.generator j=C.atlas.generator j ∧
      (normalizedLabelled C e he hes).atlas.scaling j=C.atlas.scaling j:=⟨rfl,rfl⟩

lemma normalized_uniform_height (e:ℝ) (he:0<e) (hes:e≤1/4) (j:Fin C.atlas.count):
    (normalizedLabelled C e he hes).atlas.height j=1/(2*Real.sinh e):=rfl

/-- Actual source cusp ends now have ONE fixed Margulis height, for every
original labelled finite-area topology, including the empty cusp family.
This constructor does not replace the actual surface by a numerical model. -/
theorem exists_uniform_labelled_geometry (e:ℝ) (he:0<e) (hes:e≤1/4):
    ∃D:LabelledCuspGeometry Gamma n,D.lift=C.lift ∧D.peripheral=C.peripheral ∧
      D.atlas.count=C.atlas.count ∧∀j:Fin D.atlas.count,D.atlas.height j=1/(2*Real.sinh e) := by
  exact ⟨normalizedLabelled C e he hes,rfl,rfl,rfl,fun _=>rfl⟩

end WP.V5.Spectral.UniformCusps
