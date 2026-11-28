import Four58

namespace SeriesAudit59
open Sparse57 (Point)
open Four58 (near)

def origin : Point := (0, 0, 0)

-- Internal steps must hit fresh vertices. The final step closes at the origin.
def freshWalks : Nat → Point → List Point → Nat
  | 0, p, _ => if (near p).contains origin then 1 else 0
  | k + 1, p, seen =>
    ((near p).map (fun q =>
      if seen.contains q then 0 else freshWalks k q (q :: seen))).sum

theorem rooted_squares : freshWalks 3 origin [origin] = 2 * 4 * 3 := by
  native_decide

theorem rooted_hexagons : freshWalks 5 origin [origin] = 2 * 6 * 22 := by
  native_decide

end SeriesAudit59
