use std::io::Write;

pub fn console(message: &str) {
    if cfg!(test) {
        // Only this is held back by the test runner.
        println!("{}", message);
        return;
    }
    // Whoever reads the messages can stop early, like `head` does. The result
    // is wanted all the same.
    let mut output = std::io::stdout();
    let _ = writeln!(output, "{}", message).and_then(|()| output.flush());
}
