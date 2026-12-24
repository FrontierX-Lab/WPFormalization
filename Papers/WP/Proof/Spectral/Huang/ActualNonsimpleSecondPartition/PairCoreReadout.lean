import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreBorel
import Papers.WP.Proof.Local.BoundaryWords.PointComponents

/-! Exact source traces in the full-core test for the given physical axes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace WP.V5.NSSecond

open Set
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.V5.Local.WordLines WP.V5.Local.WordMinimum
open WP.V5.Local.SupportConjugation WP.V5.Local.BoundaryWords
open scoped UpperHalfPlane MatrixGroups

/-- The literal effective deck graph of the given primitive classes is
the physical source graph lifted to its true convex domain. -/
theorem exactAxisWords_upstairsGraph_eq {j : ℕ} (B : BorderedGeometry.{u, v})
    (h : DeckRegularity B.surface) (c : Fin j → B.curves.Primitive) :
    upstairsGraph B.surface (carrier B (@Finset.image _ _ (Classical.decEq _) c Finset.univ)) =
      wordGraph (sourceGroup B.surface h)
        (exactAxisWords (fun i => primitiveAxisCode B (c i))) := by
  classical
  let S := B.surface
  let Γ := sourceGroup S h
  let a := fun i => primitiveAxisCode B (c i)
  let W := exactAxisWords a
  ext z
  constructor
  · rintro ⟨hz,hTrace⟩
    obtain ⟨p,hp,y,hy,hyEq⟩ := mem_iUnion₂.mp hTrace
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t,rfl⟩ := hy
    let u := (B.curves.representative (c i)).axis t
    have hu : u ∈ S.domain := (B.curves.representative (c i)).in_domain t
    obtain ⟨d,hd⟩ := (S.fibers u hu z hz).mp hyEq
    let g : Deck Γ := (sourceDeckEquiv S).symm d
    have hg : (g:PSL2) • u = z := by
      rw [←sourceDeckEquiv_action S g]
      simpa only [g,MulEquiv.apply_symm_apply] using hd
    let axis := sourceCurveAxis S B.curves h (c i)
    have hAx : IsAxial (a i) :=
      ⟨axis.axis, axis.isometry, axis.period, axis.period_pos, axis.translates⟩
    let w : axialWords W := ⟨a i,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem a (Finset.mem_univ i),hAx⟩⟩
    have hAxisMem : u ∈ axisSet (a i) := by
      change u ∈ axisSet (primitiveAxisCode B (c i))
      rw [primitiveAxisCode_axis_eq]
      exact mem_range_self t
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨g,u,hAxisMem,hg⟩⟩
  · intro hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    obtain ⟨g,y,hy,hEq⟩ := mem_iUnion.mp hw
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp w.property).1
    have hAxis : y ∈ axisSet (primitiveAxisCode B (c i)) := hi.symm ▸ hy
    rw [primitiveAxisCode_axis_eq] at hAxis
    obtain ⟨t,rfl⟩ := hAxis
    let u := (B.curves.representative (c i)).axis t
    let g' : sourceDeck S := g
    have hu : u ∈ S.domain := (B.curves.representative (c i)).in_domain t
    have hMove : (g' : PSL2) • u ∈ S.domain := by
      rw [← sourceDeckEquiv_action S g' u]
      exact S.invariant (sourceDeckEquiv S g') u hu
    have hzD : z ∈ S.domain := hEq ▸ hMove
    have hProj : S.project u = S.project z :=
      (S.fibers u hu z hzD).mpr ⟨sourceDeckEquiv S g', (sourceDeckEquiv_action S g' u).trans hEq⟩
    refine ⟨hzD,mem_iUnion₂.mpr ⟨c i,Finset.mem_image_of_mem c (Finset.mem_univ i),?_⟩⟩
    exact ⟨u,mem_range_self t,hProj⟩

/-- On the original finite-core quotient the Borel hull criterion tests
full support of the given physical geodesic graph itself. -/
theorem graphHullFillsDomain_iff_exactAxisWords {j : ℕ} (B : BorderedGeometry.{u, v})
    (h : DeckRegularity B.surface)
    (hCore : B.surface.domain = CoreCover.coreDomain (sourceDeck B.surface))
    (c : Fin j → B.curves.Primitive) :
    graphHullFillsDomain B.surface
      (carrier B (@Finset.image _ _ (Classical.decEq _) c Finset.univ)) ↔
      componentCoreFull (sourceGroup B.surface h)
        (exactAxisWords (fun i => primitiveAxisCode B (c i))) := by
  classical
  rw [graphHullFillsDomain_iff_point,exactAxisWords_upstairsGraph_eq B h c,hCore]
  rfl

end WP.V5.NSSecond
