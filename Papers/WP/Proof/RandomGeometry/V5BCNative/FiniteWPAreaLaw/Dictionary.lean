import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Kernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! OWN consumption of the existing SAME published finite WP dictionary:
actual full WP-area-root class law equals the actual finite BC mixture.
No desired new joint law is a field; the prior deck/EP measure dictionary is
used exactly as stated, with N nonroot leaves and N+2 cusps. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Brownian.BC.FiniteWPAreaLaw
open MeasureTheory Set Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.AreaRootedClasses
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

theorem source_kernel_ae (C : QuotientClassicalGeometry) {B : SourceBundle A hcomplete}
    {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
    {F : ClassicalFiniteGeometrySource} (D : ClassicalFiniteWPDictionary B N hs W F) :
    (fun X => surfaceGHPLaw C (B.cofiniteGroup 0 (N+2) hs X)) =ᵐ[WP.External.wpProbability G 0 (N+2)]
      (fun X => finiteKernel C F (D.encode X).1) := by
  have hgeo := Measure.ae_smul_measure D.geometry_ae
    ((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹ : ℝ≥0∞)
  filter_upwards [hgeo] with X hX
  obtain ⟨ht,_hN,a,hconn,_hlabels⟩ := hX
  let Gamma := B.cofiniteGroup 0 (N+2) hs X
  let Delta := finiteCofiniteGroup F ⟨(D.encode X).1,ht⟩
  have hc (g : PSL2) : g ∈ Gamma.val.val.group ↔ a*g*a⁻¹ ∈ Delta.val.val.group := hconn g
  have hmap : Gamma.val.val.group.map (MulAut.conj a).toMonoidHom=Delta.val.val.group := by
    ext g
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (hc b).mp hb
    · intro hg
      refine ⟨a⁻¹*g*a,?_,?_⟩
      · apply (hc _).mpr
        have he : a*(a⁻¹*g*a)*a⁻¹=g := by group
        rwa [he]
      · change a*(a⁻¹*g*a)*a⁻¹=g
        group
  change surfaceGHPLaw C Gamma=finiteKernel C F (D.encode X).1
  rw [finiteKernel,dite_eq_left ht]
  exact surfaceGHPLaw_conjugate C Gamma Delta a hmap

theorem actual_wp_area_class_law (C : QuotientClassicalGeometry) {B : SourceBundle A hcomplete}
    {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
    {F : ClassicalFiniteGeometrySource} (D : ClassicalFiniteWPDictionary B N hs W F) :
    wpGHPLaw C B 0 (N+2) hs=(fixedSizeTreeMeasure 0 N).bind (finiteKernel C F) := by
  have hf : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  rw [wpGHPLaw_eq_bind]
  calc
    (WP.External.wpProbability G 0 (N+2)).bind
        (fun X => surfaceGHPLaw C (B.cofiniteGroup 0 (N+2) hs X)) =
      (WP.External.wpProbability G 0 (N+2)).bind (fun X => finiteKernel C F (D.encode X).1) :=
        Measure.bind_congr_right (source_kernel_ae C D)
    _ = ((WP.External.wpProbability G 0 (N+2)).map (fun X => (D.encode X).1)).bind (finiteKernel C F) := by
      unfold Measure.bind
      rw [Measure.map_map (measurable_finiteKernel C F) hf]
      rfl
    _ = (fixedSizeTreeMeasure 0 N).bind (finiteKernel C F) := by rw [D.normalized_tree_law]

end WP.V5.Brownian.BC.FiniteWPAreaLaw
