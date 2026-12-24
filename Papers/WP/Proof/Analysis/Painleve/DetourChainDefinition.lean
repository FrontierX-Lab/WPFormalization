import Papers.WP.Proof.Analysis.Painleve.DetourConnector

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set

def previousGap (c : ℕ → ℝ) (r : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 2*r else c i-c (i-1)

def nextGap (c : ℕ → ℝ) (n : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  if i+1<n then c (i+1)-c i else 2*r

def circlePiece (c : ℕ → ℝ) (n : ℕ) (r : ℝ) (i : ℕ) : Piece :=
  outerArc (c i) r (previousGap c r i) (nextGap c n r i)

/-- If the last circle goes beyond L, the final constant point remains tagged
as a last-circle arc. Every line piece will therefore lie on [0,L]. -/
def finalPiece (c r L : ℝ) : Piece :=
  if c+r≤L then .line (c+r : ℝ) L else .arc c r 0 0

def incomingPiece (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) (i : ℕ) : Piece :=
  if i=0 then .line 0 (c 0-r : ℝ)
  else if i<n then connector (c (i-1)) r (c i-c (i-1))
  else finalPiece (c (n-1)) r L

/-- A concrete list of 2*n+1 ordered affine/circular pieces. The empty circle
family has exactly one genuine line segment from 0 to L. -/
def chainPiece (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) (k : ℕ) : Piece :=
  if n=0 then .line 0 L
  else if k%2=0 then incomingPiece c n r L (k/2)
  else circlePiece c n r (k/2)

def chainEnd (c : ℕ → ℝ) (n : ℕ) (r L : ℝ) : ℝ :=
  if n=0 then L else max L (c (n-1)+r)

theorem chainPiece_empty (c : ℕ → ℝ) (r L : ℝ) (k : ℕ) :
    chainPiece c 0 r L k=Piece.line 0 L := by simp [chainPiece]

theorem chainPiece_even {c : ℕ → ℝ} {n : ℕ} (hn : 0<n) (r L : ℝ) (i : ℕ) :
    chainPiece c n r L (2*i)=incomingPiece c n r L i := by
  simp [chainPiece,hn.ne']

theorem chainPiece_odd {c : ℕ → ℝ} {n : ℕ} (hn : 0<n) (r L : ℝ) (i : ℕ) :
    chainPiece c n r L (2*i+1)=circlePiece c n r i := by
  simp [chainPiece,hn.ne',Nat.add_div]

end WP.Analysis.HuYanDetour
