import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedRotationReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRootedQuadRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVertexAddresses

/-! Repointing a signed labelled tree retains the original rooted map
and sends its new distinguished point to the prescribed original vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open FiniteLabelledContour

section Transport

universe u v
variable {U : Type u} {V : Type v} {l n m : ℕ}
  (a : FiniteLabelledContour U l) (A : a.OppositeCornerPairing)
  (hl : l = 2 * m) (hu : Nat.card U = m + 1) (x : Dart l)
  (b : FiniteLabelledContour V n) (B : b.OppositeCornerPairing)
  (hn : n = 2 * m) (hv : Nat.card V = m + 1) (y : Dart n)
  (e : Dart l ≃ Dart n)
  (hR : Function.Semiconj e (a.vertexRotation A) (b.vertexRotation B))
  (hF : ∀ d, e (dartFlip d) = dartFlip (e d))
  (hX : e x = y)

include hR hF hX in
/-- A root, rotation and reversal preserving identification of contour
darts descends to a rooted map isomorphism in the fixed finite coordinates. -/
def successorRotationIso :
    RootedQuadRotation.Iso (successorRootedQuadRotation a A hl hu x)
      (successorRootedQuadRotation b B hn hv y) where
  dart := (quadDartEquiv hl).symm.trans (e.trans (quadDartEquiv hn))
  rotate_comm d := by
    let L := quadDartEquiv hl
    let N := quadDartEquiv hn
    change N (e (L.symm (L (a.vertexRotation A (L.symm d))))) =
      N (b.vertexRotation B (N.symm (N (e (L.symm d)))))
    rw [L.symm_apply_apply, N.symm_apply_apply, hR (L.symm d)]
  flip_comm d := by
    change quadDartEquiv hn (e (dartFlip ((quadDartEquiv hl).symm d))) =
      quadDartEquiv hn (dartFlip (e ((quadDartEquiv hl).symm d)))
    rw [hF]
  root_eq := by
    change quadDartEquiv hn (e ((quadDartEquiv hl).symm (quadDartEquiv hl x))) =
      quadDartEquiv hn y
    rw [Equiv.symm_apply_apply, hX]

/-- This isomorphism reads the initial vertex of each corresponding dart. -/
theorem successorRotationIso_vertex (d : Dart l) :
    let g := successorRotationIso a A hl hu x b B hn hv y e hR hF hX
    successorRootedQuadVertexEquiv b B hn hv y
      (g.vertexMap ((successorRootedQuadVertexEquiv a A hl hu x).symm (a.dartVertex d))) =
        b.dartVertex (e d) := by
  intro g
  have hD : g.dart (quadDartEquiv hl d) = quadDartEquiv hn (e d) := by
    change quadDartEquiv hn (e ((quadDartEquiv hl).symm (quadDartEquiv hl d))) = _
    rw [Equiv.symm_apply_apply]
  rw [← successorRootedQuadVertexEquiv_mk a A hl hu x d, Equiv.symm_apply_apply,
    RootedQuadRotation.Iso.vertexMap_mk, hD, successorRootedQuadVertexEquiv_mk]

end Transport

/-- Signed plane trees retain the orientation of the rooted edge. -/
abbrev SignedPlaneTree (m : ℕ) := PlaneLabelledTree m × Bool

namespace SignedPlaneTree

variable {m : ℕ} (hm : 0 < m) (s : SignedPlaneTree m)

abbrev Point := Option (PlaneSpatialVertex (originalPlaneSpatialTree s.1) 0)

abbrev contour := originalPlaneLabelledTreeContour hm s.1
abbrev pairing := originalPlaneLabelledTreePairing hm s.1
abbrev duration := originalPlaneSpatialContour_duration s.1
abbrev vertices := originalPlaneLabelledTree_vertex_card hm s.1
abbrev rootDart : Dart (originalPlaneSpatialContour (originalPlaneSpatialTree s.1) 0).length :=
  (⟨0, (s.contour hm).size_pos⟩, s.2)

/-- The classical finite successor construction with its ordered root. -/
def rotation : RootedQuadRotation m :=
  successorRootedQuadRotation (s.contour hm) (s.pairing hm) s.duration
    (s.vertices hm) (s.rootDart hm)

/-- Vertex orbits of the actual map decode as the tree vertices and the extra point. -/
def vertexEquiv : (s.rotation hm).Vertex ≃ s.Point :=
  successorRootedQuadVertexEquiv (s.contour hm) (s.pairing hm) s.duration
    (s.vertices hm) (s.rootDart hm)

def distinguished : (s.rotation hm).Vertex := (s.vertexEquiv hm).symm none

variable (r : s.Point)

local notation "C" => s.contour hm
local notation "P" => s.pairing hm
local notation "N" => s.duration
local notation "V" => s.vertices hm
local notation "D" => s.rootDart hm
local notation "Anchor" => FiniteLabelledContour.incomingAtPoint (C) r
local notation "hAnchor" => FiniteLabelledContour.incomingAtPoint_endpoint (C) r
local notation "Start" => FiniteLabelledContour.repointedRootCorner (C) r (D)
local notation "E" => FiniteLabelledContour.repointedMarkedTree_dartEquiv (C) r (P) m (N)
  (V) (Anchor) (hAnchor) (Start)

/-- The actual signed tree when the map is pointed at the chosen vertex. -/
def repoint : SignedPlaneTree m := (C).repointedMarkedTree r (P) m (N) (V) (D)

local notation "S" => s.repoint hm r

/-- The successor construction after repointing gives the same rooted map. -/
def repointIso : RootedQuadRotation.Iso ((S).rotation hm) (s.rotation hm) :=
  successorRotationIso ((S).contour hm) ((S).pairing hm) (S).duration
    ((S).vertices hm) ((S).rootDart hm) (C) (P) (N) (V) (D) (E)
    ((C).repointedMarkedTree_dartEquiv_rotate (P) r m (N) (V) (Anchor) (hAnchor) hm (Start))
    ((C).repointedMarkedTree_dartEquiv_flip r (P) m (N) (V) (Anchor) (hAnchor) (Start))
    ((C).repointedMarkedTree_dartEquiv_root (P) r m (N) (V) hm (D))

/-- Under the same rooted isomorphism, the distinguished point is precisely
the chosen vertex of the old map. -/
theorem repointIso_distinguished :
    (s.repointIso hm r).vertexMap ((S).distinguished hm) = (s.vertexEquiv hm).symm r := by
  let Z := (C).repointedMarkedTree_readout (P) r m (N) (V) (Anchor) (hAnchor) hm (Start)
  let i := Z.J.symm (Anchor)
  have ht : ((S).contour hm).target i = none := (Z.point i).mpr (by
    rw [show Z.J i = Anchor from Z.J.apply_symm_apply _]
    exact hAnchor)
  have hnew : ((S).contour hm).dartVertex (i, true) = none := by
    change (((S).contour hm).target i).map _ = none
    rw [ht]
    rfl
  have hold : (C).dartVertex (E (i, true)) = r := by
    change (C).dartVertex (dartFlip (Z.J i).val) = r
    exact (Z.point i).mp ht
  apply (s.vertexEquiv hm).injective
  rw [Equiv.apply_symm_apply, distinguished, ← hnew]
  refine Eq.trans ?_ hold
  exact successorRotationIso_vertex ((S).contour hm) ((S).pairing hm) (S).duration
    ((S).vertices hm) ((S).rootDart hm) (C) (P) (N) (V) (D) (E)
    ((C).repointedMarkedTree_dartEquiv_rotate (P) r m (N) (V) (Anchor) (hAnchor) hm (Start))
    ((C).repointedMarkedTree_dartEquiv_flip r (P) m (N) (V) (Anchor) (hAnchor) (Start))
    ((C).repointedMarkedTree_dartEquiv_root (P) r m (N) (V) hm (D)) (i, true)

end SignedPlaneTree
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
