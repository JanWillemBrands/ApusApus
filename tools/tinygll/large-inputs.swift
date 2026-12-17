import Foundation

@main
struct LargeInputs {
    static func main() {
        let cases = [(1_000, UInt64(1)), (10_000, UInt64(2)), (10_000, UInt64(3))]
        for (length, seed) in cases {
            print(program(length: length, seed: seed))
        }
    }
}
