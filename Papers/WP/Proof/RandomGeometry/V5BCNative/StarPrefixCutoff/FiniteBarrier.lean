import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCutoff.SpineLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.ReviewedFiniteCoding.Actual

/-! Actual finite-star barrier for ANY true finite active child and ANY
witness of its SAME fixed chain metric. The coding input is genuinely supplied
by the exact reviewed mature BASE construction, not a wanted barrier field. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCutoff
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier PairedSideHeight
open FiniteAnySidePriorProposal FiniteUniformRootMark DecorationPath
open WP.V5.Brownian.BC.Geometry

lemma actual_finiteSeed_children_strict (d : InfiniteStarSeed) (t : FiniteTree)
    (ht : StrictAdmissible (Real.pi/2) t.1 t.2)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) :
    ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2)
      ((finiteSeed d t).2.2 p).1 ((finiteSeed d t).2.2 p).2 := by
  classical
  intro p
  by_cases hp : p=d.2.2.1
  · have he : (finiteSeed d t).2.2 p=t := dite_eq_left hp
    rw [he]
    exact ht
  · have he : (finiteSeed d t).2.2 p=d.2.2.2.1 ⟨p,hp⟩ := dite_eq_right hp
    rw [he]
    exact ho ⟨p,hp⟩

/-- Metric regularity is a proposition on the literal chain formula; no
chosen finite-coding witness changes this same actual metric or area root. -/
theorem actual_finite_star_child_barrier_at_route_length (F : ClassicalFiniteGeometrySource)
    (d : InfiniteStarSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (t : FiniteTree) (ht : StrictAdmissible (Real.pi/2) t.1 t.2)
    (GF : GraftMetricRegularity (starData d (finiteChildCode t)))
    (p : BlackPort d.1) (v : RealChildVertex ((starData d (finiteChildCode t)).children p))
    (y : GraftRawPoint (starData d (finiteChildCode t)))
    (hy : PortBelow (starData d (finiteChildCode t)) p (v.val.val.getD []) y.1) :
    max 0 (-decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
      incomingLabel ((starData d (finiteChildCode t)).children p) v.val/2)≤
      dist (graftedAreaRoot _ GF) (graftProjection _ GF y) := by
  let df := finiteSeed d t
  have hc := actual_finiteSeed_children_strict d t ht ho
  obtain ⟨q,hq,hrep⟩ := ReviewedFiniteCoding.actual_finite_forest_full_representation df hb hc
  let R : FiniteRealization (forgetMark q) := F.realize ⟨forgetMark q,hq⟩
  obtain ⟨G0,hG0⟩ := actual_finite_representation_child_barrier_at_route_length q df hq hrep hc R
  let B : GraftedData → Prop := fun g =>
    ∀ G : GraftMetricRegularity g,
      ∀ (p : BlackPort g.patch) (v : RealChildVertex (g.children p)) (y : GraftRawPoint g),
        PortBelow g p (v.val.val.getD []) y.1 →
        max 0 (-decorationRouteLength ⟨g.patch,(g.angles,g.mark,p)⟩-incomingLabel (g.children p) v.val/2)≤
          dist (graftedAreaRoot g G) (graftProjection g G y)
  have hB : B (finiteGraftedData df) := by
    intro G
    exact hG0
  have hS : B (starData d (finiteChildCode t)) := by
    rw [starData_finite]
    exact hB
  exact hS GF p v y hy

theorem actual_finite_star_child_barrier (F : ClassicalFiniteGeometrySource)
    (d : InfiniteStarSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (t : FiniteTree) (ht : StrictAdmissible (Real.pi/2) t.1 t.2)
    (GF : GraftMetricRegularity (starData d (finiteChildCode t)))
    (p : BlackPort d.1) (v : RealChildVertex ((starData d (finiteChildCode t)).children p))
    (y : GraftRawPoint (starData d (finiteChildCode t)))
    (hy : PortBelow (starData d (finiteChildCode t)) p (v.val.val.getD []) y.1) :
    max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
      incomingLabel ((starData d (finiteChildCode t)).children p) v.val/2)≤
      dist (graftedAreaRoot _ GF) (graftProjection _ GF y) := by
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hb.2.2 p).2
  exact (max_le_max le_rfl (by linarith only [hLength])).trans
    (actual_finite_star_child_barrier_at_route_length F d hb ho t ht GF p v y hy)


lemma portBelow_child_cast (g : GraftedData) (p : BlackPort g.patch) (c : Code)
    (hc : g.children p=c) (a : List Bool) (v : GraftVertex g) :
    PortBelow g p a v ↔ ∃ u : RealChildVertex c,v=childIn g p c hc u ∧ Below c a u.val := by
  cases hc
  rfl

lemma actual_activeBelow_iff_portBelow (d : InfiniteStarSeed) (c : Code) (a : List Bool)
    (v : GraftVertex (starData d c)) :
    ActiveBelow d c a v ↔ PortBelow (starData d c) d.2.2.1 a v :=
  (portBelow_child_cast (starData d c) d.2.2.1 c (childrenFamily_active d c) a v).symm

lemma child_cast_address (g : GraftedData) (p : BlackPort g.patch) (c : Code)
    (hc : g.children p=c) (v : RealChildVertex c) :
    ((hc.symm ▸ v : RealChildVertex (g.children p)).val.val)=v.val.val := by cases hc;rfl

lemma child_cast_label (g : GraftedData) (p : BlackPort g.patch) (c : Code)
    (hc : g.children p=c) (v : RealChildVertex c) :
    incomingLabel (g.children p) (hc.symm ▸ v : RealChildVertex (g.children p)).val=
      incomingLabel c v.val := by cases hc;rfl

end WP.V5.Brownian.BC.StarPrefixCutoff
