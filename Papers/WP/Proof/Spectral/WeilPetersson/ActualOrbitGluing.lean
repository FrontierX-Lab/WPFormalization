import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitIncidence
import Papers.WP.Proof.Spectral.WeilPetersson.ActualOrbitArea
import Papers.WP.Proof.Spectral.WeilPetersson.OrbitBoundary

/-! Geometric incidence under restriction of actual multicurve tuples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Task2.CriticalMoving.Wrappers
open OrbitPhysical
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource WP.Critical.ShortConfiguration WP.Critical
open scoped ENNReal
universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T hc)
  (Ends : LabelledCutEndCompatibility W T Cuts)
  {g n r q : ℕ} (hs : WP.Stable g n) (ι : Fin q ↪ Fin r)
  (p : T.Orbit g n r) (o : T.Orbit g n q) (X : G.Moduli g n (fun _ => 0))
  (f : Fin r → H.Primitive g n X) (hp : T.orbitMem p X f) (ho : T.orbitMem o X (f ∘ ι))

local notation "D" => T.cut p
local notation "E" => T.cut o
local notation "F" => Cuts.cut p X f hp
local notation "Q" => Cuts.cut o X (f ∘ ι) ho
local notation "S" => A.model g n X

local notation "m" => parent Cuts ι hp ho

include AC Ends hs hp ho in
/-- The coarser orbit of a restricted actual tuple glues exactly the forgotten
edges, preserving the labelled ends and allowing reversal of retained cuffs. -/
theorem actual_orbit_gluing : Nonempty ((D).Gluing ι E) := by
  classical
  obtain ⟨flip, he⟩ := retained_flip AC Cuts ι hp ho
  have hcusp := cusp_parent Cuts Ends hs ι hp ho
  have hd := deleted_same AC Cuts ι hp ho
  refine ⟨⟨m, parent_surjective Cuts ι hp ho, flip, hcusp, he, hd,
    connected_parent AC Cuts ι hp ho, ?_⟩⟩
  intro c
  have hb := MulticurveCutData.sum_boundaryCount_block («D» := D) («E» := E)
    ι m flip hcusp he hd c
  have hχ := complexity_eq Cuts ι hp ho c
  have hf (a) : complexity ((D).genus a) ((D).boundaryCount a) + 2 =
      2 * (D).genus a + (D).boundaryCount a := by
    have ha := T.cut_stable p a
    unfold Stable at ha
    unfold complexity
    omega
  have hsum := congrArg (fun v : Fin (D).components → ℕ =>
    ∑ a ∈ Finset.univ.filter (fun a => m a = c), v a) (funext hf)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  rw [hb, hχ] at hsum
  have hstable := T.cut_stable o c
  unfold Stable at hstable
  unfold complexity at hsum
  omega

end WP.V5.Task2.CriticalMoving.Wrappers
