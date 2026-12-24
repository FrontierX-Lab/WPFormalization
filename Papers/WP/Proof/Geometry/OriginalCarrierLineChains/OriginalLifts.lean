import Papers.WP.Proof.Local.ClusterHulls.LiftedLines
import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Cover
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
universe u v
open scoped UpperHalfPlane
namespace WP.V5.Stage1.OriginalChains
open Set Metric WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Stage1.CollarLifted WP.V5.Stage1.ConnectedCollar WP.V5.Local.ClusterHulls

variable (B : BorderedGeometry.{u,v})

def sourceLine (c : B.curves.Primitive) (g : B.surface.Γ) : Set ℍ :=
  g.val '' range (B.curves.representative c).axis

/-- Reduce an actual original axis point to its genuine compact period
segment. No coherent SL lift or source simplicity is used. -/
theorem source_axis_period_reduction (c : B.curves.Primitive) (t : ℝ) :
    ∃ r : ℝ, ∃ n : ℤ, r ∈ Ico 0 (B.curves.length c) ∧
      (B.curves.representative c).axis t =
        ((B.curves.representative c).deck ^ n).val ((B.curves.representative c).axis r) := by
  let : MulAction B.surface.Γ ℍ := {
    smul := fun δ z => δ.val z
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let u := B.curves.representative c
  let r := toIcoMod u.period_pos 0 t
  let n := toIcoDiv u.period_pos 0 t
  refine ⟨r, n, toIcoMod_mem_Ico' u.period_pos t, ?_⟩
  change u.axis t = u.deck ^ n • u.axis r
  rw [group_zpow_axis u.deck u.axis u.period u.translates]
  congr 1
  simpa only [r, n, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul u.period_pos 0 t).symm

theorem sourceLine_period_power (c : B.curves.Primitive) (g : B.surface.Γ) (n : ℤ) :
    sourceLine B c (g * (B.curves.representative c).deck ^ n) = sourceLine B c g := by
  calc
    sourceLine B c (g * (B.curves.representative c).deck ^ n) =
        g.val '' (((B.curves.representative c).deck ^ n).val ''
          range (B.curves.representative c).axis) := by
      rw [image_image]
      rfl
    _ = sourceLine B c g := by rw [original_axis_zpow_image]; rfl

def sourceFundamentalSegment (c : B.curves.Primitive) : Set ℍ :=
  (B.curves.representative c).axis '' Icc 0 (B.curves.length c)

theorem sourceFundamentalSegment_compact (c : B.curves.Primitive) :
    IsCompact (sourceFundamentalSegment B c) :=
  isCompact_Icc.image (B.curves.representative c).isometry.continuous

theorem source_line_meets_segment (c : B.curves.Primitive) (g : B.surface.Γ) (K : Set ℍ)
    (h : (sourceLine B c g ∩ K).Nonempty) :
    ∃ η : B.surface.Γ, sourceLine B c η = sourceLine B c g ∧
      (η.val '' sourceFundamentalSegment B c ∩ K).Nonempty := by
  obtain ⟨x, ⟨_, ⟨t, rfl⟩, ht⟩, hxK⟩ := h
  obtain ⟨r, n, hr, he⟩ := source_axis_period_reduction B c t
  let η := g * (B.curves.representative c).deck ^ n
  refine ⟨η, sourceLine_period_power B c g n, x, ?_, hxK⟩
  refine ⟨_, ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩, ?_⟩
  change g.val (((B.curves.representative c).deck ^ n).val
    ((B.curves.representative c).axis r)) = x
  rw [← he]
  exact ht

/-- The original proper-orbit field bounds ALL deck transforms whose
compact period segment meets K. No group lift/discreteness axiom is added. -/
theorem finite_source_segments_meeting_compact (c : B.curves.Primitive)
    (K : Set ℍ) (hK : IsCompact K) :
    Set.Finite {g : B.surface.Γ | (g.val '' sourceFundamentalSegment B c ∩ K).Nonempty} := by
  let z := (B.curves.representative c).axis 0
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z
  obtain ⟨Q, hQ⟩ := (sourceFundamentalSegment_compact B c).isBounded.subset_closedBall z
  apply (B.surface.proper_orbit z (R + Q)).subset
  rintro g ⟨x, ⟨p, hp, he⟩, hxK⟩
  have hx : dist z x ≤ R := by simpa only [mem_closedBall, dist_comm] using hR hxK
  have hp' : dist p z ≤ Q := hQ hp
  have hg : dist x (g.val z) ≤ Q := by
    calc
      dist x (g.val z) = dist (g.val p) (g.val z) := by rw [he]
      _ = dist p z := g.val.isometry.dist_eq p z
      _ ≤ Q := hp'
  exact (dist_triangle z x (g.val z)).trans (add_le_add hx hg)

theorem finite_componentLines_meeting_compact (s : Finset B.curves.Primitive)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) (K : Set ℍ) (hK : IsCompact K) :
    Set.Finite {L : Set ℍ | L ∈ componentLines B s c ∧ (L ∩ K).Nonempty} := by
  let T (a : B.curves.Primitive) : Set B.surface.Γ :=
    {g | (g.val '' sourceFundamentalSegment B a ∩ K).Nonempty}
  have hT (a : B.curves.Primitive) : (T a).Finite := finite_source_segments_meeting_compact B a K hK
  have hf : (⋃ a ∈ s, sourceLine B a '' T a).Finite :=
    s.finite_toSet.biUnion (fun a _ => (hT a).image (sourceLine B a))
  apply hf.subset
  rintro L ⟨⟨a, ha, g, rfl, _⟩, hmeet⟩
  obtain ⟨η, he, hη⟩ := source_line_meets_segment B a g K hmeet
  exact mem_iUnion₂.mpr ⟨a, ha, η, hη, he⟩

/-- Local finiteness of the exact OLD distinct-line family, without a
simple/disjoint premise, a chosen SL lift, or a component dictionary input. -/
theorem componentLines_locallyFinite (s : Finset B.curves.Primitive)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) :
    LocallyFinite (fun L : componentLines B s c => L.val) := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  have hf := finite_componentLines_meeting_compact B s c (closedBall x 1) (isCompact_closedBall x 1)
  have hp := hf.preimage (f := fun L : componentLines B s c => L.val) Subtype.val_injective.injOn
  apply hp.subset
  rintro L ⟨p, hpL, hpx⟩
  exact ⟨L.property, p, hpL, mem_closedBall.mpr (mem_ball.mp hpx).le⟩

end WP.V5.Stage1.OriginalChains
