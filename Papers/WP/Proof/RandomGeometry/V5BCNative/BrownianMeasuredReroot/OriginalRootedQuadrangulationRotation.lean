import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDarts
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The classical finite quadrangulation is an oriented rooted map
given by rotations of its actual darts. A root-preserving dart
isomorphism is unique, so its action on vertices is unambiguous. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

/-- The classical `n`-face quadrangulation has `2n` unoriented edges. -/
abbrev QuadDart (n : ℕ) := Dart (2*n)

/-- The unchanged two orientations of an actual map edge. -/
abbrev quadEdgeFlip {n : ℕ} : Equiv.Perm (QuadDart n) := dartFlip

/-- One step either follows the vertex rotation or crosses its edge. -/
def QuadDartStep {n : ℕ} (rot : Equiv.Perm (QuadDart n)) (d e : QuadDart n) : Prop :=
  e = rot d ∨ e = quadEdgeFlip d

/-- Genus-zero rooted quadrangulations as finite rotation systems.
The four distinct darts of each face and the Euler vertex count fix
the face size and the spherical genus in the permutation model. -/
structure RootedQuadRotation (n : ℕ) where
  rotate : Equiv.Perm (QuadDart n)
  rootDart : QuadDart n
  connectedDarts : ∀ d e, Relation.ReflTransGen (QuadDartStep rotate) d e
  faceFour : ∀ d, let face : QuadDart n → QuadDart n := quadEdgeFlip.trans rotate
    (face^[4]) d = d ∧ ∀ k, 0 < k → k < 4 → (face^[k]) d ≠ d
  euler : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid rotate)) = n+2

namespace RootedQuadRotation

variable {n : ℕ}

/-- The actual vertices are the cycles of the given vertex rotation. -/
abbrev Vertex (q : RootedQuadRotation n) := Quotient (Equiv.Perm.SameCycle.setoid q.rotate)

instance (q : RootedQuadRotation n) : Finite q.Vertex := inferInstance

instance : Finite (RootedQuadRotation n) := by
  apply Finite.of_injective (fun q : RootedQuadRotation n => (q.rotate,q.rootDart))
  intro q q' h
  rcases q with ⟨r,d,hc,hf,he⟩
  rcases q' with ⟨r',d',hc',hf',he'⟩
  obtain ⟨hr,hd⟩ := Prod.mk.inj h
  change r = r' at hr
  change d = d' at hd
  subst r'
  subst d'
  rfl

/-- A genuine isomorphism of rooted embedded maps preserves the
original vertex rotation, edge reversal, and rooted oriented dart. -/
structure Iso (a b : RootedQuadRotation n) where
  dart : Equiv.Perm (QuadDart n)
  rotate_comm : ∀ d, dart (a.rotate d) = b.rotate (dart d)
  flip_comm : ∀ d, dart (quadEdgeFlip d) = quadEdgeFlip (dart d)
  root_eq : dart a.rootDart = b.rootDart

namespace Iso

variable {a b c : RootedQuadRotation n}

def refl (a : RootedQuadRotation n) : Iso a a := ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,rfl⟩

def trans (g : Iso a b) (h : Iso b c) : Iso a c where
  dart := g.dart.trans h.dart
  rotate_comm d := by
    change h.dart (g.dart (a.rotate d)) = c.rotate (h.dart (g.dart d))
    rw [g.rotate_comm,h.rotate_comm]
  flip_comm d := by
    change h.dart (g.dart (quadEdgeFlip d)) = quadEdgeFlip (h.dart (g.dart d))
    rw [g.flip_comm,h.flip_comm]
  root_eq := by
    change h.dart (g.dart a.rootDart) = c.rootDart
    rw [g.root_eq,h.root_eq]

def symm (g : Iso a b) : Iso b a where
  dart := g.dart.symm
  rotate_comm d := by
    apply g.dart.injective
    rw [Equiv.apply_symm_apply,g.rotate_comm,Equiv.apply_symm_apply]
  flip_comm d := by
    apply g.dart.injective
    rw [Equiv.apply_symm_apply,g.flip_comm,Equiv.apply_symm_apply]
  root_eq := by
    apply g.dart.injective
    rw [Equiv.apply_symm_apply,g.root_eq]

/-- The chosen oriented root and connected dart moves determine the
entire isomorphism. In particular, no automorphism fixing the root
identifies distinct pointed vertices. -/
theorem unique (g h : Iso a b) : g = h := by
  have he (d : QuadDart n) : g.dart d = h.dart d := by
    have walk := a.connectedDarts a.rootDart d
    induction walk with
    | refl => exact g.root_eq.trans h.root_eq.symm
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      · rw [g.rotate_comm,h.rotate_comm,ih]
      · rw [g.flip_comm,h.flip_comm,ih]
  have hEquiv : g.dart = h.dart := Equiv.ext he
  rcases g with ⟨gD,gR,gF,gRoot⟩
  rcases h with ⟨hD,hR,hF,hRoot⟩
  change gD = hD at hEquiv
  subst hD
  rfl

private theorem rotate_iterates (g : Iso a b) (k : ℕ) (d : QuadDart n) :
    g.dart (((a.rotate : QuadDart n → QuadDart n)^[k]) d) =
      ((b.rotate : QuadDart n → QuadDart n)^[k]) (g.dart d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',g.rotate_comm,ih]

private theorem sameCycle_map (g : Iso a b) {d e : QuadDart n} (h : a.rotate.SameCycle d e) :
    b.rotate.SameCycle (g.dart d) (g.dart e) := by
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  refine ⟨(k : ℤ),?_⟩
  have he : ((a.rotate : QuadDart n → QuadDart n)^[k]) d = e := by
    simpa only [Equiv.Perm.coe_pow] using hk
  rw [zpow_natCast,Equiv.Perm.coe_pow,←g.rotate_iterates,he]

/-- The actual point transport induced by a rooted-map isomorphism. -/
def vertexMap (g : Iso a b) : a.Vertex → b.Vertex :=
  Quotient.map g.dart (by
    intro d e h
    exact g.sameCycle_map h)

@[simp] theorem vertexMap_mk (g : Iso a b) (d : QuadDart n) : g.vertexMap ⟦d⟧ = ⟦g.dart d⟧ := rfl

theorem vertexMap_leftInverse (g : Iso a b) :
    Function.LeftInverse g.symm.vertexMap g.vertexMap := by
  intro x
  obtain ⟨d,rfl⟩ := Quotient.exists_rep x
  simp [vertexMap_mk,symm]

theorem vertexMap_rightInverse (g : Iso a b) :
    Function.RightInverse g.symm.vertexMap g.vertexMap := by
  intro x
  obtain ⟨d,rfl⟩ := Quotient.exists_rep x
  simp [vertexMap_mk,symm]

end Iso

/-- Rooted maps are the actual isomorphism classes of these rotation systems. -/
def isoSetoid (n : ℕ) : Setoid (RootedQuadRotation n) where
  r a b := Nonempty (Iso a b)
  iseqv := ⟨fun a => ⟨Iso.refl a⟩,fun ⟨g⟩ => ⟨g.symm⟩,fun ⟨g⟩ ⟨h⟩ => ⟨g.trans h⟩⟩

end RootedQuadRotation

/-- The literal finite sample space of rooted spherical quadrangulations. -/
abbrev RootedQuadrangulation (n : ℕ) := Quotient (RootedQuadRotation.isoSetoid n)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
