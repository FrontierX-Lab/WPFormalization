import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFreeFrame

/-! Order the local trinion marking by the three prescribed primitive classes. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


namespace Trinion

open FreeGroup (of)

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

def triple {X : Type} [Fintype X] (x y z : X) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h : Fintype.card X = 3) : Fin 3 ≃ X :=
  Equiv.ofBijective ![x,y,z] ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm],
     by rw [h,Fintype.card_fin]⟩)

def meridian (K : NeckCut S r w) (D : MulticurveCutData S.n r) (i : Fin S.n) :
    D.Boundary (D.cuspVertex i) → Deck Γ
  | .inl c => S.P.generator c.val
  | .inr e => (K.axis e.val.1).deck

structure Three (K : NeckCut S r w) (D : MulticurveCutData S.n r) (i : Fin S.n) where
  x : D.Boundary (D.cuspVertex i)
  y : D.Boundary (D.cuspVertex i)
  z : D.Boundary (D.cuspVertex i)
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  count : D.boundaryCount (D.cuspVertex i) = 3
  genus : D.genus (D.cuspVertex i) = 0
  first : pslConjugateOrInverse K.a (meridian K D i x)
  second : pslConjugateOrInverse K.b (meridian K D i y)
  third : pslConjugateOrInverse (K.b * K.a) (meridian K D i z)

namespace Three

variable (T : Three K D i) (M : Frame)

def order : D.Boundary (D.cuspVertex i) ≃ Fin model.n :=
  (triple T.x T.y T.z T.xy T.xz T.yz T.count).symm.trans
    (triple M.x M.y M.z M.xy M.xz M.yz (Fintype.card_fin 3))

theorem order_x : T.order M T.x = M.x := by
  let A := triple T.x T.y T.z T.xy T.xz T.yz T.count
  let B := triple M.x M.y M.z M.xy M.xz M.yz (Fintype.card_fin 3)
  change B (A.symm (A 0)) = B 0
  rw [A.symm_apply_apply]

theorem order_y : T.order M T.y = M.y := by
  let A := triple T.x T.y T.z T.xy T.xz T.yz T.count
  let B := triple M.x M.y M.z M.xy M.xz M.yz (Fintype.card_fin 3)
  change B (A.symm (A 1)) = B 1
  rw [A.symm_apply_apply]

theorem order_z : T.order M T.z = M.z := by
  let A := triple T.x T.y T.z T.xy T.xz T.yz T.count
  let B := triple M.x M.y M.z M.xy M.xz M.yz (Fintype.card_fin 3)
  change B (A.symm (A 2)) = B 2
  rw [A.symm_apply_apply]

end Three
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
